# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Exact checks behind the word on four strands, the constant in the volume bound, the conjugate ω = (uv)B(uv)⁻¹ of Bigelow's braid B and the two tests described in the paper. | Section 10 | 1 s |
| `paper/ouropen_emit.py` | Record computed values for the paper. | not named in the text | used by `compute.py` |

## What rests on a program

Programs may also serve as cross-checks. A cross-check repeats a result established independently.

| Statement | Proof and assumptions | Program and role |
| --- | --- | --- |
| For n ≥ 3, normal subgroups N_1, …, N_r of B_n (r ≥ 0), none contained in the centre, and β in B_n there are c, C > 0, k_0 and pure braids h_k in all N_i, of exponent sum 0 and word length at most Ck, such that for all k ≥ k_0 and all integers m the closure of h_k β Δ^(2m) is hyperbolic with volume at least ck. | Lean proof assuming 21 results from the literature, 1 cited from a preprint n ≥ 3, r ≥ 0, each N_i normal in B_n and not contained in the centre, β any braid. Assumes 21 results from the literature, listed by name in BARRIERS.md. One of them, Thurston on mapping tori, is cited from a preprint. | none named |
| For every integer b ≥ 1 the following are equivalent. (i) Every fibre of I on knots of braid index at most b has bounded volume. (ii) The fibre of the unknot has bounded volume. (iii) b ≤ 2, or b = 3 and q² = −1 for some q in Q. In the case b = 3 of (iii) every hyperbolic knot K of braid index 3 has vol(K) < 15.3 log(det K + 2). If no q in Q has q² = −1 and b ≥ 3, every nonempty fibre has unbounded volume. If some q in Q has q² = −1 and b ≥ 4, the fibre of every knot of braid index at most 4 has unbounded volume. | Lean proof assuming 30 results from the literature, 1 cited from a preprint Q is a finite set of roots of unity other than 1 and −1, v ≥ 0, and R and F are finite families of pairs (ribbon fusion category over ℂ, simple object) and of finite groups, possibly empty. b ≥ 1 is an integer. The later parts state their own conditions on b, Q and the knot. Assumes 30 results from the literature, listed by name in BARRIERS.md. One of them, Thurston on mapping tori, is cited from a preprint. The Lean proof uses no program. The written proof relies on two computations in exact arithmetic, which `paper/compute.py` makes. For Lemma 14 it checks that the braid h_\* on four strands has the image 1 in H₄(q) for q² = −1 and that its Burau matrix is not the identity. For the volume bound in Section 5 it checks 2v₈/log φ < 15.3 with rational bounds. | none named |
| Let S be a finite set of roots of unity, J a knot and n ≥ max(3, b(J)), and assume that −1 is not in S, or that n ≥ 5 is odd, or that n = 4 and J is the unknot. There are c > 0 and hyperbolic knots K_j, closures of positive braids and of braid index n, with the Jones values of J on S, with u(K_j) = g(K_j) → ∞ and vol(K_j) ≥ c g(K_j). | Lean proof assuming 27 results from the literature, 1 cited from a preprint S is a finite set of roots of unity, n ≥ max(3, b(J)), and −1 is not in S, or n ≥ 5 is odd, or n = 4 and J is the unknot. Assumes 27 results from the literature, listed by name in BARRIERS.md. One of them, Thurston on mapping tori, is cited from a preprint. | none named |
| Consider the fibres of the full Alexander polynomial on knots of braid index at most b. If b ≤ 3, every fibre has bounded volume. If b ≥ 5, every nonempty fibre has unbounded volume. If b = 4 and some nonempty fibre has bounded volume, the Burau representation of B_4 is faithful. | Lean proof assuming 28 results from the literature, 1 cited from a preprint J is a knot of braid index at most b, with b ≤ 3, b ≥ 5 or b = 4 in the three parts. The part for b = 4 supposes that some nonempty fibre has bounded volume. Assumes 28 results from the literature, listed by name in BARRIERS.md. One of them, Thurston on mapping tori, is cited from a preprint. The Lean proof uses no program. The written proof relies on two computations in exact arithmetic, which `paper/compute.py` makes. For b ≤ 3 it uses the volume bound of Section 5, and so the check of 2v₈/log φ < 15.3 with rational bounds. For b ≥ 5 it uses the conjugate ω of Bigelow's braid in Section 7: the program checks that the Burau matrix of ω is the identity and that its image in H₅(q) is not 1 for q of order 5. Bigelow's theorem would suffice there. | none named |
| The four theorems on the kernel principle, the dichotomy, positive witnesses and the Alexander polynomial all hold, each under its own hypotheses. | Lean proof assuming 33 results from the literature, 1 cited from a preprint The conditions of the four parts, each for its own part. Assumes 33 results from the literature, listed by name in BARRIERS.md. One of them, Thurston on mapping tori, is cited from a preprint. The Lean proof uses no program. The written proof relies on three computations in exact arithmetic, which `paper/compute.py` makes: for the braid h_\* of Lemma 14, used in the part on the dichotomy; for 2v₈/log φ < 15.3 in Section 5, used in the parts on the dichotomy and on the Alexander polynomial; and for the conjugate ω of Bigelow's braid in Section 7, used in the part on the Alexander polynomial. The program also makes two tests that no proof uses. The one on twisted unknots compares determinants in exact arithmetic. The other compares determinants of closed 3-braids exactly, and then compares the largest of 528 ratios with 15.22 in floating point. | none named |

## How to run

Start Python programs with `python3` from the directory containing the program.
The timed programs ran in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte. The `numbers.json` that they gave is the copy here, not the original that Checksums names beside it.
The timed runs used Python 3.11.2.
The Python import scan found no third-party imports.

These files belong to the edition 2027-01-01-v3 of the paper.
<!-- One edition, two numbers: readers count the editions that were published, the folder below is numbered by draft. -->
<!-- edition folder 2027-01-01-v5 -->

## Checksums

`SHA256SUMS` covers the files that were laid into this folder and its subfolders for the paper, except this `README.md` and `SHA256SUMS` itself. A file here that it does not list comes with the Lean package. Check them here with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `4ac134a4e7e47f20ff843a2f80bc6d9e3fec1ed06ac3d3d34a3217c34d84a3d2`; of this copy: `f7fedea50ff3252d52be2f00d80ad1177f4c94ab032781a3d6f3bb8d07b33639`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and where no path is given the output goes beside the script. Also, the description explains local file access. SHA-256 of the original: `f5a947a8a647e84e2a21dee47c8337de977d36fbbb3e87255c241f7c8753f99d`; of this copy: `e46084afd6a7709245362cf87a8d4a1d521dc233348d2c63a7a5fe151cdf1d5c`.
