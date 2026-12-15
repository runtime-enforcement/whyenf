# Docker image of the paper's evaluation

How to reproduce the evaluation is described in [`REPRODUCE.md`](../../../REPRODUCE.md)
at the root of the repository. This directory holds:

| File | Purpose |
|---|---|
| `Dockerfile` | The image (build context: the repository root) |
| `Dockerfile.dockerignore` | Allowlist of what enters the build context |
| `run.sh` | Builds the image (`run.sh build`) and runs a script in a fresh container |
| `entrypoint.sh` | The container's entry point (`tables`, `tableN.sh …`, `bash`) |
| `requirements/` | Pinned Python packages: system Python, GDPRSocial, AgentDojo |
| `data.sha256` | Checksums of the two large Table 1 logs |
| `vendor.sh` | Maintainers: refreshes the copy of proactive-enforcement-library in `eval/vendor/pel` |

## Maintainers

- `vendor.sh` refreshes `eval/vendor/pel` from `~/Git/proactive-enforcement-library`
  (`PEL_SRC=`). EnfGuard and MonPoly are submodules: update them with
  `git -C eval/vendor/<tool> checkout <commit>` and commit the new pointer.
- If one of the two large logs changes, run `eval/paper/large_logs.sh pack`
  and update `data.sha256`.
- `docker save enfflash-eval | gzip > enfflash-eval-image.tar.gz` archives the
  built image, e.g. for Zenodo.
