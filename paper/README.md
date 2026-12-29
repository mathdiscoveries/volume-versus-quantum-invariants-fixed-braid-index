# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Exact checks behind the word on four strands, the constant in the volume bound, the conjugate ω = (uv)B(uv)⁻¹ of Bigelow's braid B and the two tests described in the paper. | Section 10 | 1 s |
| `paper/ouropen_emit.py` | Record computed values for the paper. | not named in the text | used by `compute.py` |

## What rests on a program

The paper's list of its claims ties no statement to a program.

## How to run

Go to the folder of a program and start it there with `python3`. The programs with a time were run so, in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte.
The timed runs used Python 3.11.15.
The Python import scan found no third-party imports.

These files belong to the edition 2026-12-28-v3 of the paper.

## Checksums

`SHA256SUMS` covers the files in this folder and its subfolders except this `README.md` and `SHA256SUMS` itself. Check them here with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `compute.py`: only comments differ. SHA-256 of the original: `cc28f8d750c543f6c2bcb3ae3978db1c3a0fe1bf3ccf6af523e0e590fb246d25`; of this copy: `3f702141be29cceb9d70f3b9ae9d654d48abfb819aecfc870fbd011abec1e0c2`.
- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `4ac134a4e7e47f20ff843a2f80bc6d9e3fec1ed06ac3d3d34a3217c34d84a3d2`; of this copy: `f7fedea50ff3252d52be2f00d80ad1177f4c94ab032781a3d6f3bb8d07b33639`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. Also, the description explains local file access. SHA-256 of the original: `f5a947a8a647e84e2a21dee47c8337de977d36fbbb3e87255c241f7c8753f99d`; of this copy: `e46084afd6a7709245362cf87a8d4a1d521dc233348d2c63a7a5fe151cdf1d5c`.
