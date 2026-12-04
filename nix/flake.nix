{
  description = "Tiger compiler in Rust";
  inputs = {
    nixpkgs.url = "https://channels.nixos.org/nixos-26.11/nixexprs.tar.zst";
    flake-utils.url = "github:numtide/flake-utils";
    rust-overlay = {
      url = "github:oxalica/rust-overlay";
      inputs.nixpkgs.follows = "nixpkgs";
    };
  };

  outputs = { nixpkgs, flake-utils, rust-overlay, ... }:
    with flake-utils.lib; eachSystem ["x86_64-linux" "aarch64-darwin"] (system:
      let
        pkgs = import nixpkgs {
          inherit system;
          overlays = [ rust-overlay.overlays.default ];
        };
        inherit (pkgs) lib stdenv;

        # Rust toolchain: pinned by rust-toolchain.toml (the repository root
        # symlinks to the copy next to this file, so rustup users get the
        # same channel).  It must match the toolchain Verus was built with.
        rustToolchain = pkgs.rust-bin.fromRustupToolchainFile ./rust-toolchain.toml;

        # LLVM for tiger-codegen: inkwell's `llvm22-1`, through llvm-sys 221.
        # The binary cache has it for both systems.  `dev` holds
        # `llvm-config`, which tells llvm-sys where the libraries are.
        # TODO(backend): move to LLVM 23 with nixos-26.11.  26.05's
        # llvmPackages_23 is not in the binary cache on aarch64-darwin, and
        # its test suite fails when it is built from source.
        llvm = pkgs.llvmPackages_22.llvm;

        # Verus: the upstream binary release.  It is not in nixpkgs, and it
        # dlopens the exact `librustc_driver` of `rustToolchain`, so it is
        # wrapped to find that toolchain instead of going through rustup.
        verusRelease = {
          version = "0.2026.10.26.d17fbd0";
          assets = {
            aarch64-darwin = {
              name = "arm64-macos";
              hash = "sha256-XmK+RGpdp4LWTK7uQbsUkMiqPGXAr+OA0cHcviB1cf8=";
            };
            x86_64-linux = {
              name = "x86-linux";
              hash = "sha256-NhZ00F8MGyycP01bxWqPsquSQe0MzsoneAZowpK7SUA=";
            };
          };
        };

        verus = let asset = verusRelease.assets.${system}; in
          stdenv.mkDerivation {
            pname = "verus";
            inherit (verusRelease) version;
            src = pkgs.fetchurl {
              url = "https://github.com/verus-lang/verus/releases/download/"
                + "release/${verusRelease.version}/"
                + "verus-${verusRelease.version}-${asset.name}.zip";
              inherit (asset) hash;
            };
            sourceRoot = "verus-${asset.name}";

            nativeBuildInputs = [ pkgs.unzip pkgs.makeWrapper ]
              ++ lib.optional stdenv.hostPlatform.isLinux pkgs.autoPatchelfHook;
            buildInputs = lib.optionals stdenv.hostPlatform.isLinux [
              rustToolchain
              stdenv.cc.cc.lib
              pkgs.zlib
            ];
            # Only the runtime artefacts; the release also ships cargo's
            # intermediate build directories.
            installPhase = ''
              runHook preInstall
              mkdir -p $out/libexec/verus $out/bin
              cp -r verus cargo-verus rust_verify z3 verusdoc \
                vstd.vir *.rlib *${stdenv.hostPlatform.extensions.sharedLibrary} \
                version.json $out/libexec/verus/
              for exe in verus cargo-verus; do
                makeWrapper $out/libexec/verus/$exe $out/bin/$exe \
                  --set VERUS_USE_RUSTUP 0 \
                  --set VERUS_Z3_PATH $out/libexec/verus/z3 \
                  --prefix PATH : ${rustToolchain}/bin \
                  ${lib.optionalString stdenv.hostPlatform.isDarwin
                    "--prefix DYLD_FALLBACK_LIBRARY_PATH : ${rustToolchain}/lib"}
              done
              runHook postInstall
            '';
            dontStrip = true;
            meta.platforms = builtins.attrNames verusRelease.assets;
          };
      in {
        packages = { inherit verus; };

        devShells.default = pkgs.mkShellNoCC {
          packages = [
            # rustc, cargo, rustfmt, clippy, rust-analyzer, rust-src, ...
            rustToolchain
            verus
            llvm.dev
          ];

          LLVM_SYS_221_PREFIX = "${llvm.dev}";

          # `nix develop` sets $out to $PWD/outputs/out and the ld wrapper
          # adds `-rpath $out/lib`; the space in this checkout's path splits
          # that argument and breaks linking of build scripts.
          NIX_NO_SELF_RPATH = 1;
        };
      });
}
