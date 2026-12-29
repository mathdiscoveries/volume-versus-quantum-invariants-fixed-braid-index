# Unbounded hyperbolic volume among knots of fixed braid index sharing quantum invariants (Lean 4)

> **Disclosure:** Generated and checked by AI systems. No human mathematician has yet refereed the proof.

This package states and proves in Lean 4 a result on normal subgroups of braid groups and the hyperbolic volume of closed
braids. It has four parts, (A) to (D), and a theorem that joins them. The proofs assume 33 theorems from the literature on hyperbolic
geometry, surfaces and knots that Mathlib does not have.

## Scope and Verified Claims

`Challenge.lean` states four theorems, the parts (A) to (D), and as a fifth statement their conjunction, which adds no result.
`Solution.lean` proves all five. `comparator.json` lists them. The proofs use only the axioms
`propext`, `Classical.choice` and `Quot.sound`. Each theorem from the literature is a separate hypothesis, described in `BARRIERS.md` and
registered in `UnboundedHyperbolicVolumeAmongKnotsFixedBraid/fidelity.json`.
One of these theorems, Thurston on mapping tori, is cited from a preprint (arXiv:math/9801045).

Bₙ is the braid group on n strands, Δ² the full twist, and b(K) the braid index. A set of knots has bounded volume if
some real number bounds the volumes of its hyperbolic members.

1. **(A) Kernel principle**, `kernel_principle_A`, assuming 21 theorems from the literature. Let n ≥ 3, let N₁, …, Nᵣ (r ≥ 0) be normal subgroups of Bₙ,
   none contained in the centre, and let β ∈ Bₙ. There are c, C > 0, a natural number k₀, and pure braids h_k in all Nᵢ, of exponent sum 0 and
   word length at most Ck, such that for all k ≥ k₀ and all integers m the closure of h_k β Δ^(2m) is hyperbolic with
   volume at least ck. The constants do not depend on m.
2. **(B) Dichotomy**, `sharp_volume_dichotomy_B`, assuming 30 theorems from the literature. Fix a finite set Q of roots of unity without 1 and −1, an integer v ≥ 0, a
   finite family R of pairs of a ribbon fusion category over ℂ and a simple object, and a finite family F of finite groups. The
   joint invariant I consists of the HOMFLY polynomials P(a, q) for q in Q with a free, the rational Vassiliev invariants of order
   at most v, the framing-independent Reshetikhin–Turaev invariants for R, and the numbers of homomorphisms from the knot group to the groups in F. For every integer b ≥ 1 these are
   equivalent: every fibre of I on knots of braid index at most b has bounded volume; the fibre of the unknot has bounded
   volume; b ≤ 2, or b = 3 and q² = −1 for some q in Q. If b = 3 and some q in Q has q² = −1, every hyperbolic knot K of braid
   index 3 has vol(K) < 15.3·log(det(K) + 2). If no q in Q has q² = −1 and b ≥ 3, every nonempty fibre is unbounded. If some q
   in Q has q² = −1 and b ≥ 4, the fibre of every knot of braid index at most 4 is unbounded.
3. **(C) Positive braids**, `positive_braid_witnesses_C`, assuming 27 theorems from the literature. Let S be a finite set of roots of unity, J a knot and
   an integer n ≥ max(3, b(J)). Assume that −1 ∉ S, or that n ≥ 5 is odd, or that n = 4 and J is the unknot. There are c > 0 and
   hyperbolic knots K_j, closures of positive braids and of braid index n, with V_{K_j}(z) = V_J(z) for z in S,
   u(K_j) = g(K_j) → ∞ and vol(K_j) ≥ c·g(K_j).
4. **(D) Alexander polynomial**, `whole_alexander_dichotomy_D`, assuming 28 theorems from the literature. On knots of braid index at most b, every fibre of the
   full Alexander polynomial has bounded volume if b ≤ 3, and every nonempty fibre is unbounded if b ≥ 5. If b = 4 and one
   nonempty fibre has bounded volume, the Burau representation of B₄ is faithful.

The fifth compared statement, `braid_normal_subgroups_volume_dichotomy`, is the conjunction of (A) to (D), assuming all 33 theorems from
the literature. Its proof only puts the four theorems together.

## How the proof goes

- **(A)** A braid acts on the sphere with n + 1 punctures. Gromov products in the curve graph give a pseudo-Anosov class in the
  image of the intersection of the subgroups, and a linear lower bound for the translation length of the classes of h_k β. The bound passes
  to the arc graph. The theorem of Futer and Schleimer turns it into a tall cusp of large area at the braid axis, and long Dehn
  filling gives a lower bound for the volume of the closed braid for every number of full twists.
- **(B)** For each invariant in I and n ≥ 3 there is a normal subgroup of Bₙ, not contained in the centre, whose elements of exponent sum 0
  can be multiplied to a braid without changing the invariant of its closure. For the HOMFLY polynomial at q² = −1 this needs n ≥ 4. For
  n = 3 and q² = −1 the determinant bounds the volume.
- **(C)** Apply (A) to the common Temperley–Lieb cell-module kernel for each z ∈ S other than ±1, adding the Burau kernel at −1 if −1 ∈ S. Enough full twists make the braids positive.
- **(D)** (A) is applied to the kernel of the Burau representation, which for n ≥ 5 contains the image of a conjugate of Bigelow's braid.

`sources/lean-proof.md` compares each lemma of the written proof with the Lean theorem that proves or replaces it.

## Layout

- `Challenge.lean`: definitions, the 33 theorems from the literature as propositions, and the five statements. It imports only Mathlib.
- `Solution.lean`: the same statements with proofs. `comparator.json`: the list of the five theorems and the permitted axioms.
- `UnboundedHyperbolicVolumeAmongKnotsFixedBraid/`: the library.
  - `Defs`: the definitions and the theorems from the literature, as in `Challenge.lean`.
  - `BraidBasics`, `KnotIsotopy`, `HyperbolicCusp`: braid groups, isotopy of closed braids, volume and cusps.
  - `MappingClass`, `ArcToCurve`: Lemmas 2.0 to 2.9 and (A).
  - `PlaneSeparation`, `PlaneMoves`, `PlaneForks`, `BoundaryCurves`, `ArcSides`, `ArcPairs`: arcs and curves in the punctured plane, for Lemma 2.9.
  - `HeckeHomfly`, `RibbonTwists`, `RibbonTrace`, `FiniteGroups`, `SingularKnots`, `VassilievKernel`: Lemmas 3.1 to 3.6.
  - `HeckeSkein`, `BurauTrace`: for a braid word on n ≥ 2 strands that closes to a knot, the ideal of the Alexander polynomial from the (n − 1) × (n − 1) minors of the unreduced Burau matrix minus the identity.
  - `ThreeBraids`, `Invariants`: closed 3-braids and (B).
  - `TLCell`, `TLTwist`, `TLTrace`, `TLHecke`, `TLJones`: Temperley–Lieb cell modules and the Jones polynomial.
  - `PositiveWitnesses`: (C). `BigelowBraid`, `AlexanderBurau`: the Burau kernel, (D) and the combined theorem.
  - `WrittenForms`: the translation length as a limit, and the skein relation of the HOMFLY polynomial.
  - `Main`: gathers the modules above. `Sanity`: 267 theorems with witnesses for hypotheses and tests of definitions. `Verify`: axiom report for 774 theorems.
- `BARRIERS.md`: what each assumed theorem says. `sources/`: the target, the written proof, the search log and the guide to the Lean proof.

## Prior Work and Antecedents

Results that this package proves again, adapts, or states and proves in part:

- **Cumrun Vafa** (1988), *"Toward classification of conformal theories"* (`https://doi.org/10.1016/0370-2693(88)91603-6`) — `lemma_3_3_vafa` adapts Vafa's determinant argument. It proves that for a ribbon fusion category over C there is m ≥ 1 such that the twist of every simple object is an m-th root of unity. Modularity is not assumed.
- **Theodore B. Stanford** (1996), *"Braid commutators and Vassiliev invariants"* (`https://doi.org/10.2140/pjm.1996.174.269`) — `lemma_3_6_vassiliev_inv` formalizes one direction, for knots: multiplying a braid by an element of the (v+1)-th term of the lower central series of the pure braid group keeps every rational Vassiliev invariant of order at most v of its closure, when the closure is a knot. It assumes `ArtinBraidClosureInvariance`.
- **Theodore B. Stanford**, *"Vassiliev invariants and knots modulo pure braid subgroups"* (`https://arxiv.org/abs/math/9805092`, arXiv:math/9805092) — `lemma_3_6_vassiliev_inv` formalizes one direction of Theorem 0.2: for r ≥ 1, knots that agree modulo the r-th term of the lower central series of a pure braid group have the same Vassiliev invariants of order less than r. It is stated for rational invariants and assumes `ArtinBraidClosureInvariance`. The converse is not formalized.
- **Stephen Bigelow** (1999), *"The Burau representation is not faithful for n = 5"* (`https://arxiv.org/abs/math/9904100`, arXiv:math/9904100) — `bigelowOmega_mem_burauKer` checks that ω has trivial unreduced Burau matrix, and `lemma_6_1_burauKer_not_le_center` for n = 5 gives Theorem 1.2, assuming `BraidGroupCenter`. With B = u⁻¹v⁻¹uv as in Bigelow (pp. 399, 403), commWord gives the conjugate ω = uvu⁻¹v⁻¹ = (uv)B(uv)⁻¹. That ω is not trivial is proved by another argument, on a Temperley–Lieb cell module.
- **D. D. Long and M. Paton** (1993), *"The Burau representation is not faithful for n ≥ 6"* (`https://doi.org/10.1016/0040-9383(93)90030-Y`) — `lemma_6_1_burauKer_not_le_center` for n ≥ 6 proves that the kernel of the unreduced Burau representation is not contained in the centre, assuming `BraidGroupCenter`. The proof uses the image of a conjugate of Bigelow's 5-strand braid.
- **D. D. Long** (1986), *"A note on the normal subgroups of mapping class groups"* (`https://doi.org/10.1017/S0305004100063957`) — For braid groups, Long’s result gives a nontrivial intersection for any two normal subgroups not contained in the centre. `lemma_2_7_inter_noncentral` proves for n ≥ 3 that two normal subgroups of B_n not contained in the centre have an intersection not contained in the centre. It assumes 14 theorems from the literature on surfaces and braids. Long's proof was not compared.
- **F. A. Garside** (1969), *"The braid group and other groups"* (`https://doi.org/10.1093/qmath/20.1.235`) — The written proof of (C), `sources/proof.md` §5.3, uses Garside's factorization of the half twist, Δ = X_i σ_i with X_i a positive word, to turn the words of the witnesses into positive braids. It is used as quoted in Birman and Brendle (2005), §5.1, item (G3). The original article was not read. Lean proves separately, in `exists_posWord_fullTwist_mul_inv_sigma`, that the full twist times the inverse of any generator is a positive braid.
- **Louis H. Kauffman** (1987), *"State models and the Jones polynomial"* (`https://doi.org/10.1016/0040-9383(87)90009-7`) — Introduces the bracket state model of the Jones polynomial. The written proof of (C) names Kauffman for the homomorphism from B_n to the units of the Temperley–Lieb diagram algebra. It is used here as quoted in Kauffman and Lomonaco (2007), §5. That section credits the representation to Jones and the diagrammatic approach to Kauffman. The original was not read, only its abstract. Lean does not define the diagram algebra. `tlGenUnit` and `tlCellRep` adapt the formula σ_i ↦ A·1 + A⁻¹ E_i to the cell modules, and the proof of `positive_braid_witnesses_C` uses `tlCellRep`.
- **Louis H. Kauffman and Samuel J. Lomonaco, Jr.** (2007), *"A 3-Stranded Quantum Algorithm for the Jones Polynomial"* (`https://arxiv.org/abs/0706.0020`, arXiv:0706.0020) — doi:10.1117/12.719399. Checked in §§4–5 (PDF pp. 4–7), not read in full. Section 4 treats the Temperley–Lieb diagram algebra over ℤ[A,A⁻¹] with δ = −A² − A⁻². The Jones representation for general n in §5 (p. 6) sends σ_i to A·1 + A⁻¹ E_i and σ_i⁻¹ to A⁻¹·1 + A E_i, with b_i and U_i there denoting σ_i and E_i here. Lean adapts this formula directly to the cell modules for any unit A in a commutative ring with δ = −A² − A⁻². In `TLCell`, `tlGenUnit` verifies the inverses and `tlCellRep` checks the braid relations directly on the cell modules. Part (C) uses these actions to compare Jones evaluations via `jonesEvalKnot_eq_of_tlCellRep_eq` in `TLJones`.
- **Tetsuya Ito** (2015), *"A kernel of a braid group representation yields a knot with trivial knot polynomials"* (`https://arxiv.org/abs/1402.2028`, arXiv:1402.2028) — In Theorem 1, multiplying an n-braid that closes to the unknot by a suitable element of a noncentral normal subgroup of B_n gives a hyperbolic knot of braid index n and arbitrarily large genus. Corollary 2 gives infinitely many hyperbolic knots sharing a given knot’s values of finitely many quantum invariants if every corresponding representation is nonfaithful on B_n. `kernel_principle_A` changes that result: it bounds volume instead of genus. For finitely many subgroups it gives a sequence of braids h_k and a c > 0 such that, once k is large, the closure of h_k β Δ^(2m) has volume at least c·k for every integer m. Its proof is different and uses the curve graph and Dehn filling.
- **Alexander Stoimenow**, *"Properties of closed 3-braids"* (`https://arxiv.org/abs/math/0606435`, arXiv:math/0606435) — Stoimenow proves that only finitely many 3-braid links share a given nonzero Alexander polynomial. The first part of `whole_alexander_dichotomy_D` proves only a consequence for b ≤ 3, that hyperbolic knots of braid index at most b with the same Alexander polynomial have bounded volume. It goes through the determinant and assumes theorems from the literature. Finiteness is not proved.
- **Tara Brendle, Dan Margalit, and Andrew Putman** (2015), *"Generators for the hyperelliptic Torelli group and the kernel of the Burau representation at t = -1"* (`https://arxiv.org/abs/1211.4018`, arXiv:1211.4018) — Theorem C gives generators for the kernel of the Burau representation at t = −1. For odd n ≥ 3, `burauHomR_negOne_fullTwist_sq_eq_one` independently proves by matrix calculation that Δₙ⁴ lies in this kernel. The proof of `burauHomR_negOne_ker_not_le_center` embeds Δ₃⁴ in Bₙ for n ≥ 4. Lean does not prove the full generation theorem.
- **Jozef H. Przytycki** (1998), *"3-coloring and other elementary invariants of knots"* (`https://doi.org/10.4064/-42-1-275-295`, arXiv:math/0608172) — The written proof of (C) uses the Fox colouring formula via the homology of the double branched cover [Co]. In `positive_braid_witnesses_C`, Lean obtains the evaluations at -1 via Burau minors, including `burauHomR_negOne_minors_span`, without the cover.
- **Benson Farb and Dan Margalit** (2012), *"A Primer on Mapping Class Groups"* (`https://doi.org/10.1515/9781400839049`) — The written proof uses the twist images [Br] for noncentrality. It also uses faithfulness on curves [Cu]. Lean proves `sigma_pow_not_mem_center` and `delta3_pow4_not_mem_center` by matrices and derives the four-puncture case of `modActCurve_faithful` from the slope hypotheses. Assumed in Lean, not proved: `BirmanBraidMappingClass`, `BraidGroupCenter`, `BraidAxisDehnFilling`, `ThurstonPennerPseudoAnosov`, `FarbMargalitCurveFaithful`, `FourPuncturedSphereSlopes`, `FourPuncturedSpherePSL2`.
- **Joan S. Birman** (1974), *"Braids, Links, and Mapping Class Groups"* (`https://doi.org/10.1515/9781400881420`) — The written proof uses the reduced Burau determinant and full-twist formulas [Bu]. For a braid word on n ≥ 2 strands that closes to a knot, it also uses that the (n − 1) × (n − 1) minors of the unreduced Burau matrix minus the identity generate the Alexander ideal. Lean proves this in `burau_minors_span_eq` from the trace of the Hecke algebra. Lean uses this and a change of basis at -1 in `lemma_4_1_a_det_lower` and a determinant argument in `burauKer_inf_center_eq_bot`. Assumed in Lean, not proved: `BraidGroupCenter`, `BraidAxisDehnFilling`, `ArtinBraidGroupPresentation`, `ArtinBraidClosureInvariance`, `MarkovBraidStabilization`, `MarkovTheorem`.
- **Albert Fathi, François Laudenbach, and Valentin Poénaru** (2012), *"Thurston's Work on Surfaces"* (`https://doi.org/10.1515/9781400839032`) — The written proof uses continuity of the action on PMF and equivariance of the curve map [NT]. Lean derives these properties for the puncture stabilizer by reindexing functions in `continuous_modActProj`, `modActProj_curveToProj` and `modActPMF_val`. Assumed in Lean, not proved: `ThurstonPMFCompactHausdorff`, `ThurstonCurveEmbeddingPMF`, `NielsenThurstonDynamics`, `PseudoAnosovUniqueErgodicity`, `DehnTwistConvergence`.
- **Andrei A. Markov** (1936), *"Über die freie Äquivalenz der geschlossenen Zöpfe"* (`https://www.mathnet.ru/eng/sm5359`) — The written proof of (C) uses Markov destabilisation to identify the closure of σ₁⁻¹σ₂σ₃ with the unknot. Lean proves the negative crossing case, that σ₁⁻¹ on two strands closes to the unknot, by an explicit isotopy in `orientedAmbientIsotopic_negTwist2_unknot`. The lemma `orientedAmbientIsotopic_unknot_special4` combines it with the assumed positive stabilization for `positive_braid_witnesses_C`. Assumed in Lean, not proved: `MarkovBraidStabilization`, `MarkovTheorem`.
- **Vaughan F. R. Jones** (1987), *"Hecke algebra representations of braid groups and link polynomials"* (`https://doi.org/10.2307/1971403`) — The written proof of the trace formula uses the Jones and Kauffman–Lins decomposition of Temperley–Lieb diagrams [TL]. Lean proves an operator version in `tl_decomp_E0_gen`, reducing words to linear combinations with at most one E₀ for `tlTrace_E0_shift`. Assumed in Lean, not proved: `HOMFLYIsotopyInvariance`.
- **Louis H. Kauffman and Sóstenes L. Lins** (1994), *"Temperley–Lieb Recoupling Theory and Invariants of 3-Manifolds"* (`https://doi.org/10.1515/9781400882533`) — The written proof of the trace formula uses the Jones and Kauffman–Lins decomposition of Temperley–Lieb diagrams [TL]. Lean proves an operator version in `tl_decomp_E0_gen`, reducing words to linear combinations with at most one E₀ for `tlTrace_E0_shift`.
- **Pavel Etingof, Shlomo Gelaki, Dmitri Nikshych, and Victor Ostrik** (2015), *"Tensor Categories"* (`https://doi.org/10.1090/surv/205`) — Remark 8.10.3 notes that renormalizing framed link invariants gives invariants of unframed links. The proof in sources/proof.md uses the twist-corrected quantum trace as a knot invariant. Lean proves invariance by checking the Markov moves. Assuming `MarkovTheorem`, `rtBraid_eq_of_isotopic` shows that for each ribbon pair, `rtBraid` gives equal values on any two single-cycle braid words whose closures are ambient isotopic as oriented knots.

Related work that Lean does not use:

- **Efstratia Kalfagianni** (2004), *"Alexander polynomial, finite type invariants and volume of hyperbolic knots"* (`https://arxiv.org/abs/math/0411384`, arXiv:math/0411384) — Constructs hyperbolic knots of large volume with trivial Alexander polynomial and, up to a low order, the finite type invariants of the unknot. The braid index is not bounded. Not used in Lean.
- **Efstratia Kalfagianni**, *"A note on quantum 3-manifold invariants and hyperbolic volume"* (`https://arxiv.org/abs/0710.0076`, arXiv:0710.0076) — Constructs hyperbolic knots of large volume that share quantum invariants at finitely many roots of unity of large order with the unknot. The braid index is not bounded. Not used in Lean.
- **Alexander Stoimenow** (1998), *"Positive knots, closed braids and the Jones polynomial"* (`https://arxiv.org/abs/math/9805078`, arXiv:math/9805078) — Shows that only finitely many positive knots share a whole knot polynomial. Context for part (C), which fixes values at finitely many roots of unity. Not used in Lean.
- **Michał Jabłonowski**, *"Unity of Jones polynomials in the unit circle and the plane"* (`https://arxiv.org/abs/2603.14585`, arXiv:2603.14585) — For each root of unity other than -1, some knot in a family of double-twist knots has Jones polynomial 1 there. Context for part (C). Not used in Lean.
- **Tetsuya Ito** (2011), *"Braid ordering and the geometry of closed braid"* (`https://arxiv.org/abs/0805.1447`, arXiv:0805.1447) — doi:10.2140/gt.2011.15.473. If a braid closes to a knot and has Dehornoy floor at least three, the knot is hyperbolic if and only if the braid is pseudo-Anosov. Volumes are not estimated. Not used in Lean.
- **Misha Schmalian** (2026), *"Cusp shape and fractional Dehn twists of fibred hyperbolic 3-manifolds"* (`https://arxiv.org/abs/2411.08966`, arXiv:2411.08966) — doi:10.1090/tran/9606. Theorem 4 estimates the volume of the hyperbolic closure of a braid with a large Dehornoy floor by the least length of a conjugate in a certain generating set, up to a factor that depends on n. No subgroups or invariants are prescribed. Not used in Lean.
- **Joan S. Birman and Tara E. Brendle** (2005), *"Braids: A Survey"* (`https://arxiv.org/abs/math/0409205`, arXiv:math/0409205) — Survey with the formula for the Alexander polynomial of a closed braid from the reduced Burau matrix. Its §5.1, item (G3), states Garside's factorization of the half twist, which the written proof of (C) uses. Not used in Lean.
- **Jean-Pierre Otal** (1996), *"The hyperbolization theorem for fibre manifolds of dimension 3"* (`https://zbmath.org/0855.57003`) — A published proof of Thurston's theorem on mapping tori, which Lean assumes as ThurstonMappingTorusHyperbolic and cites from arXiv:math/9801045.
- **Alexander Stoimenow** (2007), *"Graphs, determinants of knots and hyperbolic volume"* (`https://doi.org/10.2140/pjm.2007.232.423`) — Bounds the volume of a nontrivial nonsplit alternating link by the logarithm of its determinant. Context for the bound at braid index 3 in part (B), which is not limited to alternating knots. Not used in Lean.
- **Stephan D. Burton** (2017), *"The determinant and volume of 2-bridge links and alternating 3-braids"* (`https://arxiv.org/abs/1704.02344`, arXiv:1704.02344) — Proves vol(K) < 2π·log det(K) for hyperbolic alternating closed 3-braids. For these knots the bound is better than the one in part (B). Not used in Lean.
- **Adam Giambrone** (2016), *"Semi-adequate closed braids and volume"* (`https://arxiv.org/abs/1406.7337`, arXiv:1406.7337) — Two-sided volume bounds for some semi-adequate closed 3-braids. Context for part (B). Not used in Lean.
- **Thiago de Paiva, Connie On Yu Hui, and José Andrés Rodríguez Migueles** (2026), *"The Lorenz braid index and hyperbolic volume"* (`https://arxiv.org/abs/2609.14931`, arXiv:2609.14931) — Notes that the braid index alone does not bound the volume, and bounds the volume by another index. No invariants are prescribed. Not used in Lean.
- **Vasudha Bharathram, Joan S. Birman, and Tara E. Brendle** (2026), *"The Burau representation of the braid group is faithful for n = 4"* (`https://arxiv.org/abs/2607.05283`, arXiv:2607.05283) — An unrefereed preprint that claims a proof that the Burau representation of B₄ is faithful. The proof was not checked here. If it is correct, the third part of (D) has a true conclusion. Not used in Lean.

Other sources of the theorems from the literature that Lean assumes:

- **George D. Mostow** (1968), *"Quasi-conformal mappings in n-space and the rigidity of hyperbolic space forms"* (`https://doi.org/10.1007/BF02684590`) — Assumed in Lean, not proved: `MostowPrasadRigidity`. Prasad extended the theorem to finite volume.
- **Gopal Prasad** (1973), *"Strong rigidity of Q-rank 1 lattices"* (`https://doi.org/10.1007/BF01418789`) — Assumed in Lean, not proved: `MostowPrasadRigidity`.
- **Wei-Liang Chow** (1948), *"On the algebraical braid group"* (`https://doi.org/10.2307/1969050`) — Assumed in Lean, not proved: `BraidGroupCenter`.
- **Howard A. Masur and Yair N. Minsky** (1999), *"Geometry of the complex of curves I: Hyperbolicity"* (`https://arxiv.org/abs/math/9804098`, arXiv:math/9804098) — Assumed in Lean, not proved: `MasurMinskyHyperbolic`, `MasurMinskyPositiveTranslation`.
- **Erica Klarreich** (2022), *"The boundary at infinity of the curve complex and the relative Teichmüller space"* (`https://doi.org/10.4171/GGD/662`, arXiv:1803.10339) — Assumed in Lean, not proved: `KlarreichBoundary`.
- **Ursula Hamenstädt** (2006), *"Train tracks and the Gromov boundary of the complex of curves"* (`https://doi.org/10.1017/CBO9781139106993.009`, arXiv:math/0409611) — Another proof of Klarreich’s boundary theorem. The proof requires 3g − 3 + m ≥ 2 for genus g and m punctures, hence n ≥ 4 for the sphere with n + 1 punctures. Not used in Lean.
- **Martin R. Bridson and André Haefliger** (1999), *"Metric Spaces of Non-Positive Curvature"* (`https://doi.org/10.1007/978-3-662-12494-9`) — Assumed in Lean, not proved: `BridsonHaefligerQuasiGeodesic`.
- **Allen Hatcher** (1991), *"On triangulations of surfaces"* (`https://doi.org/10.1016/0166-8641(91)90050-V`) — Assumed in Lean, not proved: `ArcGraphConnected`.
- **William P. Thurston**, *"Hyperbolic structures on 3-manifolds, II: Surface groups and 3-manifolds which fiber over the circle"* (`https://arxiv.org/abs/math/9801045`, arXiv:math/9801045) — Assumed in Lean, not proved: `ThurstonMappingTorusHyperbolic`.
- **William P. Thurston** (1982), *"Three dimensional manifolds, Kleinian groups and hyperbolic geometry"* (`https://doi.org/10.1090/S0273-0979-1982-15003-0`) — Assumed in Lean, not proved: `TorusKnot2NonHyperbolic`.
- **David Futer and Saul Schleimer** (2014), *"Cusp geometry of fibered 3-manifolds"* (`https://arxiv.org/abs/1108.5748`, arXiv:1108.5748) — Assumed in Lean, not proved: `FuterSchleimerCuspHeight`.
- **David Futer, Efstratia Kalfagianni, and Jessica S. Purcell** (2008), *"Dehn filling, volume, and the Jones polynomial"* (`https://arxiv.org/abs/math/0612138`, arXiv:math/0612138) — Assumed in Lean, not proved: `FKPLongDehnFilling`.
- **David Futer, Efstratia Kalfagianni, and Jessica S. Purcell** (2010), *"Cusp areas of Farey manifolds and applications to knot theory"* (`https://arxiv.org/abs/0808.2716`, arXiv:0808.2716) — Assumed in Lean, not proved: `FKPThreeBraidNormalForm`, `FKPThreeBraidHyperbolic`, `FKPThreeBraidVolume`.
- **Emil Artin** (1925), *"Theorie der Zöpfe"* (`https://doi.org/10.1007/BF02950718`) — Assumed in Lean, not proved: `ArtinBraidGroupPresentation`, `ArtinBraidClosureInvariance`.
- **Christian Kassel and Vladimir Turaev** (2008), *"Braid Groups"* (`https://doi.org/10.1007/978-0-387-68548-9`) — Assumed in Lean, not proved: `ArtinBraidClosureInvariance`, `MarkovBraidStabilization`, `MarkovTheorem`.
- **John R. Stallings** (1978), *"Constructions of fibred knots and links"* (`https://doi.org/10.1090/pspum/032.2/520522`) — Assumed in Lean, not proved: `StallingsPositiveBraidGenus`.
- **Marc Kegel, Lukas Lewark, Naageswaran Manikandan, Filip Misev, Léo Mousseau, and Marithania Silvero**, *"On unknotting fibered positive knots and braids"* (`https://arxiv.org/abs/2312.07339`, arXiv:2312.07339) — Theorem 1.2 gives u(K) ≤ g(K) by exhibiting g(K) unknotting changes in every positive braid diagram of a knot K. Lean takes this bound as part of the hypothesis `KegelPositiveBraidUnknotting`.
- **Lee Rudolph** (1983), *"Braided surfaces and Seifert ribbons for closed braids"* (`https://doi.org/10.1007/BF02564622`) — For a knot K that closes a positive braid, Rudolph gives the upper bound u(K) ≤ g(K). Lean takes this bound as part of the hypothesis `KegelPositiveBraidUnknotting`.
- **Lee Rudolph** (1993), *"Quasipositivity as an obstruction to sliceness"* (`https://arxiv.org/abs/math/9307233`, arXiv:math/9307233) — For a knot K that closes a positive braid, the slice-Bennequin inequality gives u(K) ≥ g(K). Lean takes this bound as part of the hypothesis `KegelPositiveBraidUnknotting`.
- **John Franks and R. F. Williams** (1987), *"Braids and the Jones polynomial"* (`https://doi.org/10.1090/S0002-9947-1987-0896009-2`) — Assumed in Lean, not proved: `FranksWilliamsBraidIndex`.

## Remarks on dated records

The following remarks clarify the search log and the scope of the statements.

- Restatement A, line 14 of the search log, gives the ranges of the paper. In (B) and (C) they are wider than those of the compared theorems. In (B) the unbounded cases are b ≥ 4 or b = 3 with no q in Q satisfying q² = −1. When such a q occurs, the compared theorem gives unboundedness for base knots of braid index at most 4 for b ≥ 4. Proposition 19 covers the remaining base knots in the paper. In (C) take an integer n ≥ max(3, b(J)). If −1 belongs to S, the compared theorem requires odd n ≥ 5 or n = 4 with J the unknot. Proposition 24 extends the unknot case to all positive multiples of 4. In (D) every nonempty Alexander fibre has unbounded volume for b ≥ 5. At b = 4 the argument gives this conclusion only under the assumption that the Burau representation of B₄ is nonfaithful.
- In Lemma 2.1 of `sources/proof.md` take m ≥ 1. For m = 0 the left side is zero and the proposed lower bound is 2(a + δ).
- In row C14 of `sources/litsearch.md` the quoted sentence is from the Abstract (p. 1) of Klarreich, arXiv:1803.10339v1. Theorem 1.2 (p. 3) treats T_el(S). The statement on the boundary of the curve complex is Theorem 1.3 (p. 3), and the one on sequences of curves that converge to it is Theorem 1.4 (p. 4). The paper and `BARRIERS.md` cite Theorems 1.3 and 1.4.
- For `ArcGraphConnected`, the connectivity assertion for arcs incident to the preferred puncture follows Definition 1.2 in §1 of Futer–Schleimer, arXiv:1108.5748v2.
- The list of claims, `fidelity.json` and the docstring of `braid_normal_subgroups_volume_dichotomy` call all 33 assumed results published theorems. One of them, Thurston's theorem on mapping tori, is cited from the
  preprint arXiv:math/9801045. J.-P. Otal published a proof in Astérisque 235 (1996).

## Verification

```sh
lake build UnboundedHyperbolicVolumeAmongKnotsFixedBraid Solution
lake env lean UnboundedHyperbolicVolumeAmongKnotsFixedBraid/Verify.lean
```

Companion page: https://mathdiscoveries.org/results/volume-versus-quantum-invariants-fixed-braid-index

Note: `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from the audited source file to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, and `source_sha256` is the digest of the source file before reader-copy edits. A Lean file whose comments changed after an earlier audit, with its Lean code unchanged, also carries its digest at that audit. `per_file_sha256` in `receipt.json` lists only Lean files, as shipped; for the other files named in `READER_CHECKSUMS.json`, that list is the source.
