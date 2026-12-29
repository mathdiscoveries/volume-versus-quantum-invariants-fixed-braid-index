# From the written proof to the Lean proof

This guide goes through `sources/proof.md` from start to end. For each lemma or separate argument it names the Lean
theorem that proves it, or the one that takes its place.

- **proved**: Lean proves the written statement. Published theorems it takes as hypotheses are named after "given".
- **replaced**: the Lean proof takes another route, or Lean proves less than the written step and that is enough.
  The last column says what Lean proves.
- **not formalized**: no theorem depends on the step, and Lean does not prove it.

All names lie in the namespace `UnboundedHyperbolicVolumeAmongKnotsFixedBraid`, and each module is a file in the folder of
that name. A name marked "private" cannot be used outside its file. Conventions for the whole table:

- `BraidGroup n` is Bₙ, Δ² is `fullTwist n`, and generators are numbered from 0 in Lean, so σ₁ is `sigma 0`.
- 𝒞 is `CurveGraph n`, and 𝒜 is `ArcGraph n`. The stable translation length `stableTransLen` is an infimum over k ≥ 1.
- "Given the 13 surface theorems" means given `FourPuncturedSphereSlopes`, `FourPuncturedSpherePSL2`,
  `FarbMargalitCurveFaithful`, `ThurstonPMFCompactHausdorff`, `ThurstonCurveEmbeddingPMF`, `NielsenThurstonDynamics`,
  `PseudoAnosovUniqueErgodicity`, `DehnTwistConvergence`, `ThurstonPennerPseudoAnosov`, `MasurMinskyHyperbolic`,
  `MasurMinskyPositiveTranslation`, `KlarreichBoundary` and `BridsonHaefligerQuasiGeodesic`.
- "Single-cycle word" means a braid word whose permutation is a single cycle, so that its closure is a knot.

## Section 0, notation

| Step of the written proof | Status | Lean theorem and module | What Lean proves |
|---|---|---|---|
| τ is a limit and equals the infimum | replaced | `tendsto_dist_iterate_div` (`WrittenForms`) | For a map of a connected graph to itself that keeps distances. Lean does not treat isometries of other metric spaces. |
| τ does not depend on the point | replaced | `stableTransLen_basepoint_indep` (`MappingClass`) | The same setting: connected graphs and maps that keep distances. |
| τ is invariant under conjugation and inversion | replaced | `stableTransLen_curve_conj`, `stableTransLen_curve_inv` (`MappingClass`) | Only for mapping classes on 𝒞, when 𝒞 is connected. |
| The other sign convention gives mirror images | not formalized | | Lean fixes one convention, in which the letter `(i, true)`, with i counted from 0, is σᵢ₊₁ and has exponent 1. |
| v₈ is four times Catalan's constant, 3.6638… | not formalized | | Lean defines v₈ by the integral −8∫₀^{π/4} log(2 sin t) dt and proves v₈ < 3.68 (private `vOct_lt` in `ThreeBraids`). |

## Section 1, published results

The published theorems are hypotheses in Lean, and `BARRIERS.md` lists them. The table covers what the written text derives
from them or adds to them.

| Step of the written proof | Status | Lean theorem and module | What Lean proves |
|---|---|---|---|
| [Br]: Bₙ → G is onto with kernel the centre | proved | `braidToModHom_surjective`, `braidToModHom_ker`, `braidToModHom_braidOf` (`MappingClass`) | For n ≥ 3, given `BirmanBraidMappingClass`. The homomorphism sends the braid of a word to the inverse of its monodromy class. |
| [Br]: σᵢ² and Δ₃² go to Dehn twists | replaced | `sigma_pow_not_mem_center`, `delta3_pow4_not_mem_center` (`BraidBasics`) | Lean does not identify these images. It proves by matrices that σ₁^m is not central for n ≥ 3 and m ≥ 1, and that Δ₃⁴ is not central for n ≥ 4. |
| [NT]: consequences for F⁺ and F⁻ under inverses, conjugation and commuting classes | replaced | `modActPMF_mul`, `isPseudoAnosov_conj`, `isPseudoAnosov_inv`, `isMinimalPMF_modActPMF` (`MappingClass`) | The action on PMF, and that conjugates and inverses of pseudo-Anosov classes are pseudo-Anosov. The statements on F⁺ and F⁻ are carried out inside the proofs of Lemmas 2.5 to 2.8. Lean has no separate theorem for them. |
| [NT]: a pseudo-Anosov class fixes no curve, and F⁺, F⁻ are not of the form [a] | replaced | `lemma_2_6_not_fix_twist_orbit` (`MappingClass`) | The first part holds by the definition `IsPseudoAnosov`, since a fixed curve makes a class reducible. For the second part Lean proves only, given `ThurstonPMFCompactHausdorff`, `ThurstonCurveEmbeddingPMF`, `DehnTwistConvergence` and `NielsenThurstonDynamics`, that for n ≥ 3, pseudo-Anosov φ₀, minimal F and curve a, some T with the convergence property for a has φ₀(T^j F) ≠ T^j F for some j ≥ 0 (Lemma 2.6). |
| [Cu]: for n ≥ 3 an element of G that fixes every curve is trivial | proved | `modActCurve_faithful` (`MappingClass`) | Given `FarbMargalitCurveFaithful` for n ≥ 4, and `FourPuncturedSphereSlopes` and `FourPuncturedSpherePSL2` for n = 3. |
| [Bu]: splitting over ℚ(t), ψ(Δ²) = tⁿI, and the formula for det(I − ψ(γ)) | replaced | `burauKer_inf_center_eq_bot` (`BraidBasics`), `lemma_4_1_a_det_lower` (`ThreeBraids`) | Lean does not prove these formulas. It uses the ideal of the (n − 1) × (n − 1) minors of Ψ(γ) − I (`burau_minors_span_eq` in `BurauTrace`), determinants of Burau matrices, and for n = 3 an explicit integer change of basis at t = −1. The first theorem named here assumes `BraidGroupCenter`, and the second `HOMFLYIsotopyInvariance`. |
| [Co]: Fox colourings and the double branched cover | replaced | `burauHomR_negOne_minors_span` (`PositiveWitnesses`) | Not used in Lean. The Burau matrix at t = −1 takes its place, with `burau_minors_span_eq` (`BurauTrace`), see Section 5.1. |
| [Bu]: the (n − 1) × (n − 1) minors of Ψ(γ) − I generate the ideal (Δ_K) | proved | `burau_minors_span_eq` (`BurauTrace`) | For a single-cycle word w on n ≥ 2 strands, with Δ read off from `homflyBraid`. Each (n − 1) × (n − 1) minor is a unit times the one without the first row and column. With t = s⁻² and the exponent sum e(w), the product of that one and (−1)^(n−1) s^(e(w)−n+1) is the Hecke trace of w at a = 1 and z = s − s⁻¹. |
| [TL]: diagrams of TLₙ | replaced | private `tl_decomp_E0_gen` (`TLTrace`) | For n ≥ 2, words in the operators Eᵢ on the cell modules reduce to words with at most one E₀, up to linear combinations. |
| [FKP1]: the filled manifold satisfies geometrization | not formalized | | `FKPLongDehnFilling` is stated for complements of closed braids and has no such premise. |

## Section 2, proof of (A)

| Step of the written proof | Status | Lean theorem and module | What Lean proves |
|---|---|---|---|
| Lemma 2.0 | replaced | `lemma_2_0_pos_trans_n3` (`MappingClass`) | The same statement for `ModGroup 3`, given `FourPuncturedSphereSlopes`, `FourPuncturedSpherePSL2` and `MasurMinskyHyperbolic`. The proof uses integer matrices and nested sectors of slopes, not geodesics of the Farey tessellation. |
| 0 ≤ (y,z)ₓ ≤ min of the two distances, and the product is 1-Lipschitz | replaced | `gromovProd_nonneg`, `gromovProd_lip_left` (`MappingClass`) | In connected graphs, nonnegativity and the Lipschitz bound in the first entry. By `gromovProd_symm` it holds in the second too. The upper bound by the distances has no separate theorem. |
| (2.1) | proved | `gromovProd_add_swap` (`MappingClass`) | In every graph. |
| (2.2) | replaced | `MasurMinskyHyperbolic` (hypothesis) | It is part of this published theorem, for n ≥ 3. |
| Change of the base point | proved | `gromovProd_lip_base` (`MappingClass`) | In connected graphs. |
| Lemma 2.1 | proved | `lemma_2_1_chain` (`MappingClass`) | For m ≥ 1, in every graph that satisfies (2.2) with δ. |
| Lemma 2.2 | proved | `lemma_2_2_trans_lower'` (`MappingClass`) | In a connected graph with (2.2), for a map that keeps distances and has a right inverse. Lean states the first inequality. The second one is the hypothesis. |
| Lemma 2.3 | replaced | `lemma_2_3_gromov_bounded` (`MappingClass`) | For n ≥ 3 and f, f′, g and g′ in `ModGroup n` fixing the preferred puncture, given `FourPuncturedSphereSlopes`, `FourPuncturedSpherePSL2`, `MasurMinskyHyperbolic`, `MasurMinskyPositiveTranslation`, `NielsenThurstonDynamics`, `PseudoAnosovUniqueErgodicity`, `KlarreichBoundary` and `BridsonHaefligerQuasiGeodesic`. F⁺ is given as a minimal fixed point to which all orbits of curves converge. |
| Lemma 2.4 | replaced | `lemma_2_4_pA_of_pos_trans` (`MappingClass`) | For n ≥ 3 and g in `ModGroup n` fixing the preferred puncture, given `MasurMinskyHyperbolic`. |
| Lemma 2.5 | proved | `lemma_2_5_normal_has_pA` (`MappingClass`) | For n ≥ 3, given the 13 surface theorems. |
| Lemma 2.6 | replaced | `lemma_2_6_not_fix_twist_orbit` (`MappingClass`) | For n ≥ 3 and any minimal F in PMF, given `ThurstonPMFCompactHausdorff`, `ThurstonCurveEmbeddingPMF`, `DehnTwistConvergence` and `NielsenThurstonDynamics`. For each pseudo-Anosov φ₀ in G and curve a there exists a class T with the stated convergence for a and some j ≥ 0 with φ₀(T^j F) ≠ T^j F. Lean does not identify T with the Dehn twist. |
| Lemma 2.7 | proved | `lemma_2_7_inter_noncentral` (`MappingClass`) | For n ≥ 3, given the 13 surface theorems and `BirmanBraidMappingClass`. |
| Lemma 2.8 | proved | `lemma_2_8_disjoint_foliation` (`MappingClass`) | For n ≥ 3, given the 13 surface theorems. |
| Section 2.3: π(v) is not empty, its elements have distance at most 2, and π(gv) = gπ(v) | replaced | `arcBoundaryCurves_nonempty_and_diam` (`ArcSides`), `arcBoundaryCurves_modActArc` (`BoundaryCurves`) | The first two for n ≥ 3. Lean does not prove that curves around the same side of an arc are isotopic, only that they are at distance at most 2. For the third, Lean states that g maps π(v) into π(gv). `arcBoundaryCurves` is defined by which punctures a curve encloses, without regular neighbourhoods. Lean does not count the elements of π(v). |
| Lemma 2.9, distance between boundary curves of adjacent arcs | replaced | `arcBoundaryCurves_adj_dist_le_ten` (`ArcPairs`) | The bound 10 in place of 2, for n ≥ 3. If two punctures can be joined off both arcs, which always holds for n ≥ 4 (`eq_three_of_not_joined`), a curve around them is disjoint from a boundary curve of each arc. Otherwise n = 3 and each boundary curve leaves out one puncture. If these two punctures differ, Lean finds curves around the two sides that meet at most twice. If they are the same, Lean straightens both arcs near this puncture, their common end, and finds curves around sides of the new arcs that are equal or each meet a common circle at most twice. Each of these is at distance at most 4 from the boundary curve of the old arc. The other steps of the bound join curves around the same side. Lean uses arcs and curves in the plane (`PlaneSeparation`, `PlaneMoves`, `PlaneForks`), not regular neighbourhoods. It does not prove the bound 4 on intersection numbers of the case n = 3. |
| Lemma 2.9, τ(g) is at most twice the translation length on 𝒜 | replaced | `lemma_2_9_arc_to_curve` (`ArcToCurve`) | With the factor 10 in place of 2, for n ≥ 3, given `MasurMinskyHyperbolic` and `ArcGraphConnected`. |
| Theorem A: Pₙ and ker e are not contained in the centre | proved | `pureBraidSubgroup_not_le_center`, `zeroExpSubgroup_not_le_center` (`BraidBasics`) | For n ≥ 3. Lean uses Burau matrices for Pₙ and strand permutations for ker e, not Dehn twists. |
| Theorem A: ker e is the commutator subgroup | not formalized | | Lean works with the kernel of e. |
| Theorem A: translation length of g_k | replaced | inside `kernel_principle_A` (`ArcToCurve`) | Lean applies Lemma 2.3 directly to the Gromov product of g_k x and g_k⁻¹x at x, with a bound B, where the text first bounds the product of h̄^k x and g_k⁻¹x. This gives τ(g_k) ≥ kt − D − 2B − 2δ for large k, where the text has 4δ. Lean chooses k₀ so that kt/2 ≥ D + 2B + 4δ and kt/20 > 13·536(n − 1)⁴ for all k ≥ k₀. In place of (2.3) this gives the lower bound kt/20 for the translation length of g_k on 𝒜, where the text has kt/4. |
| Theorem A: a slope that meets λ once has length at least the height H | proved | `cuspHeight_le_cuspSlopeLen` (`HyperbolicCusp`) | For h > 0, ω₁ ≠ 0 and Im(ω̄₁ω₂) > 0, the slopes qω₁ + εω₂ with q an integer and ε = ±1. |
| Theorem A: the volume is at least half the cusp area | proved | `cuspArea_div_two_le_covolume` (`HyperbolicCusp`) | For a discrete torsion-free group of covolume v and an embedded horoball. It rests on `measurePreserving_of_isHypIsometry` in the same module. |
| Theorem A: moving the boundary torus inwards | replaced | inside `kernel_principle_A` (`ArcToCurve`) | `FKPLongDehnFilling` is stated for the horoball itself, so Lean applies it with ℓ = 4π ≤ 13 < H and moves nothing. |
| Theorem A: the filling and the constant c | replaced | `kernel_principle_A` (`ArcToCurve`) | (A) in full, given the 21 published theorems of its statement, with h_k = h^k. The constant c is smaller than that of the text, since Lemma 2.9 has the factor 10. C is the larger of 1 and the word length of h. |
| Remark after Theorem A, parts (1), (2) and (3) | not formalized | | Lean does not prove these three examples. |

## Section 3, subgroups that the invariants do not see

| Step of the written proof | Status | Lean theorem and module | What Lean proves |
|---|---|---|---|
| The skein relation of the HOMFLY polynomial | replaced | `homflyBraid_skein` (`WrittenForms`) | For `homflyBraid` on the words α σᵢ τ, α σᵢ⁻¹ τ and α τ, for all braid words α, τ on n strands. Lean states no skein relation for link diagrams that are not closed braids. |
| Lemma 3.1 | replaced | `lemma_3_1_homflySlice_inv` (`HeckeHomfly`) | For q not in {0, 1, −1} and words w_h, w_β, where the braid of w_h lies in `heckeKerR (q - q⁻¹) n` and w_h has exponent sum 0. This kernel is that of the action of Bₙ on functions on Sₙ, and it takes the place of the condition h − 1 ∈ I_q. |
| Lemma 3.2 | replaced | `lemma_3_2_hecke_power_kernel` (`HeckeHomfly`) | For n ≥ 2, d ≥ 1, q^d = 1 and q² ≠ ±1, NC(σ₁^{2d}) lies in the same kernel. |
| Lemma 3.3(a), the determinant relation | replaced | private `vafa_relation` (`RibbonTwists`) | For simple objects with twists θᵢ, θⱼ, θₖ, θₗ and d = dim Hom(X_l, (Xᵢ⊗Xⱼ)⊗Xₖ), the power (θᵢθⱼθₖθₗ)^d is a product of powers of twists with exponents ≥ 0 and sum 3d. Lean does not prove the formula for the exponents in terms of fusion numbers. |
| Lemma 3.3(a), the twists are roots of unity | proved | `lemma_3_3_vafa` (`RibbonTwists`) | One m ≥ 1 with θ^m = 1 for the twists of all simple objects. The matrix argument is that of the text, with the exponents above. |
| Lemma 3.3(b) | replaced | `lemma_3_3_rt_ker_noncentral`, `lemma_3_3_rtBraid_inv` (`RibbonTwists`) | The kernel of the action of Bₙ on V^{⊗n} is not contained in the centre for n ≥ 3, and `rtBraid` agrees on two words of equal exponent sum whose braids differ by an element of the kernel. The kernel takes the place of NC(σ₁^{2m_V}). |
| The Reshetikhin–Turaev invariant does not depend on the braid | proved | `rtBraid_eq_of_isotopic` (`RibbonTrace`) | For single-cycle words, given `MarkovTheorem`. The text takes this from the literature. Lean proves that `rtBraid` does not change under conjugation or when a strand is added with one crossing. |
| Lemma 3.4, the kernel | replaced | `lemma_3_4_hurwitz_ker_noncentral` (`FiniteGroups`) | For n ≥ 3 the kernel is not contained in the centre. Lean does not state that it has finite index. |
| Lemma 3.4, the count | replaced | `homCountKnot_closedBraid`, `lemma_3_4_homCount_inv` (`FiniteGroups`) | For a single-cycle word on n strands and a finite group G, the homomorphisms from the knot group of its closure to G are as many as the points of Gⁿ fixed by the Hurwitz action of the word. The numbers are equal for two single-cycle words whose braids differ by an element of the kernel. Both are given `ArtinBraidGroupPresentation`, the presentation of the knot group. The text states the count for all braid closures, links with several components included. The proof of (B) uses it only for knots. |
| Lemma 3.5, h_e − 1 ∈ I_q for q² = −1 | replaced | `lemma_3_5_heWord4_mem_heckeKer` (`HeckeHomfly`) | The braid of the 124-letter word `heWord4` lies in `heckeKerR (q - q⁻¹) 4`, that is, it acts as 1 on the 24-dimensional module. The kernel of Lean multiplies out the word over the Gaussian integers. |
| Lemma 3.5, e(h_e) = 0 and h_e is not central | proved | `wordExpSum_heWord4`, `lemma_3_5_heWord4_not_mem_center` (`HeckeHomfly`) | The second given `BraidGroupCenter`. Lean checks that the Burau matrix at t = 2 modulo 5 differs from the identity. |
| Lemma 3.5, the remark on commutators of weights 4 and 5 | not formalized | | |
| Lemma 3.6, γ_{v+1}(Pₙ) is normal and not contained in the centre | replaced | `pureLCS_normal`, `lemma_3_6_pureLCS_noncentral` (`VassilievKernel`) | The statement for n ≥ 3, with `pureLCS n v` for γ_{v+1}(Pₙ). Lean uses iterated commutators of σ₁² with σ₂² and a matrix entry that grows. It does not prove that a free group of rank 2 embeds. |
| Lemma 3.6, invariance | proved | `lemma_3_6_vassiliev_inv` (`VassilievKernel`) | Given `ArtinBraidClosureInvariance`, for a braid whose closure is a knot. Lean uses the rational group algebra, and `pureBraidSubgroup_eq_normalClosure_sq` for the quotient Sₙ. `isResolvedSingularKnot_resolveSingularBraid` (`SingularKnots`) proves that the closure of a singular braid word α₀ σ_{i₁} α₁ ⋯ σ_{i_m} α_m, with m singular crossings σ_{i_j}, is a singular knot in S³ with m double points, if its permutation is a single cycle and none of the m + 1 braid words α₀, …, α_m is empty. The αⱼ in the proof of Lemma 3.6 may be empty, so that proof first puts a pair σᵢσᵢ⁻¹ in front of every αⱼ, which leaves the braids unchanged, and uses `ArtinBraidClosureInvariance` to compare the invariants. |

## Section 4, proof of (B)

| Step of the written proof | Status | Lean theorem and module | What Lean proves |
|---|---|---|---|
| Lemma 4.1(a) | replaced | `lemma_4_1_a_det_lower` (`ThreeBraids`) | φ^{2s} ≤ det(K) + 2, with ≤ where the text has a strict inequality, for a single-cycle word whose braid is conjugate to the normal form with s ≥ 1 and exponents ≥ 1. Given `HOMFLYIsotopyInvariance`. |
| Lemma 4.1(b), 2v₈/log φ < 15.3 | proved | `lemma_4_1_b_const_bound` (`ThreeBraids`) | By a bound for the integral that defines v₈. Lean does not compute the decimals 15.227…. |
| Lemma 4.1(b), the volume bound | replaced | `lemma_4_1_braid3_vol_bound` (`ThreeBraids`) | The bound with 153/10, for an oriented knot of braid index 3 with hyperbolic complement. Given the three theorems `FKPThreeBraid…` and `HOMFLYIsotopyInvariance`. The intermediate bound with 2v₈/log φ has no separate theorem. |
| The list of normal subgroups | replaced | private `heckeKer_noncentral` (`Invariants`), `lemma_3_3_rt_ker_noncentral`, `lemma_3_4_hurwitz_ker_noncentral`, `lemma_3_6_pureLCS_noncentral` | Lean intersects the kernels themselves, not the normal closures: for each q in Q the Hecke kernel, then γ_{v+1}(Pₙ), and for each pair in R and each group in F its kernel. For q² = −1 the Hecke kernel is used for all n ≥ 4, with h_e on the first four strands. This assumes `BraidGroupCenter`. |
| Lemma 4.2 | replaced | inside `sharp_volume_dichotomy_B` (`Invariants`) | Proved there for the kernels above. It has no separate theorem. |
| (B), unbounded fibres (1) and (2) | proved | `sharp_volume_dichotomy_B` (`Invariants`), fourth and fifth part | Given the 30 published theorems of its statement. |
| (B), bounded fibres: I determines det(K) if q² = −1 | proved | `hdet_eq` inside `sharp_volume_dichotomy_B` (`Invariants`), using `homflySlice_eval_one_of_sq_neg_one` (`HeckeHomfly`) | For a single-cycle word w on n ≥ 1 strands, the value at a = 1 of the slice of `homflyBraid w` is Δ(−1). Given `HOMFLYIsotopyInvariance`, applying this to both representatives and taking absolute values gives equal determinants. |
| (B), knots of braid index at most 2 are not hyperbolic | proved | `not_isHyperbolic_of_braidIndex_le_two` (`Invariants`) | Given `TorusKnot2NonHyperbolic` and `ArtinBraidClosureInvariance`. |
| (B), equivalences and the displayed inequality | proved | `sharp_volume_dichotomy_B` (`Invariants`), first three parts | Given the 30 published theorems of its statement. |

## Section 5, proof of (C)

| Step of the written proof | Status | Lean theorem and module | What Lean proves |
|---|---|---|---|
| Section 5.1, the maps κ | replaced | `burauHomR` at `negOneUnit` (`BraidBasics`, `PositiveWitnesses`) | Lean uses the Burau matrix at t = −1 over ℤ. The matrix of a generator is that of κ(σᵢ). The proof of (C) does not use the general abelian-group colouring operations `foxStep` and `foxWord`. |
| Lemma 5.1(a) | not formalized | | Lean uses no colourings and no double branched cover. |
| Lemma 5.1(b) | replaced | `burauHomR_negOne_minors_span`, `laurentEvalNegOne_eq_of_burauHomR_negOne_eq` (`PositiveWitnesses`) | For n ≥ 2, two single-cycle words with the same Burau matrix at t = −1 have the same value Δ(−1). |
| Lemma 5.1(c) | replaced | `laurentEvalNegOne_specialUnknot4_twist` (`PositiveWitnesses`) | Lean proves Δ(−1) = 1 for single-cycle 4-strand words with the Burau matrix at t = −1 of σ₁⁻¹σ₂σ₃Δ^{2m}. The proof exhibits a 3 × 3 minor of that matrix minus I equal to 1. |
| Lemma 5.1(d) | proved | `jonesEvalKnot_neg_one_of_braid`, `alexanderOfHOMFLY_eval_neg_one_mod_four`, `odd_knotDet_of_braid` (`HeckeHomfly`) | V_K(−1) = Δ_K(−1), this value is 1 modulo 4, and det(K) is odd, for closures K of single-cycle words on n ≥ 1 strands, given `HOMFLYIsotopyInvariance` where K appears. The proof uses the parity of the exponents of z (`homflyBraid_z_support`), not the Conway polynomial. |
| Lemma 5.2, formula for κ(Δₙ²) | replaced | `burauHomR_negOne_fullTwist_mulVec` (`PositiveWitnesses`) | For n ≥ 2 the Burau matrix of Δ² at t = −1 sends v to 2S(v)𝟏 + (−1)ⁿv, where S is the alternating sum. |
| Lemma 5.2, consequences | replaced | `burauHomR_negOne_fullTwist_sq_eq_one`, `burauHomR_negOne_fullTwist_zpow_even_mulVec`, `burauHomR_negOne_ker_not_le_center` (`PositiveWitnesses`) | The matrix of Δ⁴ is 1 for odd n ≥ 3. For even n ≥ 2 the matrix of Δ^{2m} sends v to v + 2mS(v)𝟏. For n ≥ 4 the kernel of the representation is not contained in the centre, given `BraidGroupCenter`. |
| Section 5.2, TLₙ, its diagrams and the modules W_{n,p} | replaced | `tlE_sq`, `tlE_braid`, `tlE_comm`, `tlCellRep` (`TLCell`) | Lean defines the operators Eᵢ on half-diagrams and proves the Temperley–Lieb relations for them. It does not define the diagram algebra. |
| Lemma 5.3 | replaced | `tlTrace_shift`, `tlTrace_E0_shift` (`TLTrace`), `tlTrace_ocneanuTrace_C` (`TLJones`) | Lean takes the weighted sum of traces on the modules as the definition of the trace, and proves the two reduction rules for n ≥ 1, with the new strand on the left. For nonzero complex A with A⁴ ≠ 1 and n ≥ 1, the weighted trace of the action of a Hecke algebra element on the modules is δ times its Ocneanu trace, the trace that defines the HOMFLY polynomial. The coefficients are evaluated at a = A⁻⁴ and z = A⁻² − A². Lean does not prove the formula tr(D) = δ^{loops}. |
| (5.1) and σᵢ^M ↦ 1 | replaced | `tlCellRep_sigma_pow_eq_one` (`TLCell`) | For a complex A with A⁴ ≠ −1, A^M = 1 and M even, on every module W_{n,p}. |
| Lemma 5.4 | replaced | `lemma_5_4_tlCellRep_fullTwist_scalar`, `tlCellRep_fullTwist_zpow_eq_one` (`TLTwist`) | For n ≥ 3, given `BraidGroupCenter`: Δ² acts on W_{n,p} over ℤ[A, A⁻¹] as ±A^r. So (Δ²)^m acts as 1 for even m with A^m = 1. The text has no restriction on n. |
| The value c_{n,p} = A^{p²+2p−3n} for n ≤ 5 | not formalized | | |
| Lemma 5.5 | replaced | `homflyEvalTL_homflyBraid_eq_jones`, `sum_heckeWord_tlTWord_C`, `jonesEvalKnot_eq_of_tlCellRep_eq` (`TLJones`) | The formula itself has no separate theorem. For n ≥ 1 and A⁴ ≠ ±1, two single-cycle words that act equally on every W_{n,p} and have equal values (−A⁻³)^{e(w)} close to knots with the same Jones value at A⁻⁴, given `HOMFLYIsotopyInvariance`. |
| Section 5.3, σ₁⁻¹σ₂σ₃ closes to the unknot | proved | `orientedAmbientIsotopic_unknot_special4` (`KnotIsotopy`) | Given `MarkovBraidStabilization`. The step from σ₁⁻¹ to the unknot is an explicit isotopy. |
| Section 5.3, a braid on n ≥ b(J) strands closes to J | proved | `exists_braidWord_of_le` (`KnotIsotopy`) | Given `MarkovBraidStabilization`. |
| Section 5.3, the subgroups N₁ and N₂ | replaced | inside `positive_braid_witnesses_C` (`PositiveWitnesses`) | For each z in S other than 1 and −1, the common kernel of the actions on the modules W_{n,p}. If −1 ∈ S, also the kernel of the Burau representation at t = −1. |
| Section 5.3, Δ²σᵢ⁻¹ is positive | proved | `exists_posWord_fullTwist_mul_inv_sigma` (`BraidBasics`) | For every n and every generator. |
| Section 5.3, negative letters absorb full twists | proved | `exists_posWord_absorb_fullTwist` (`BraidBasics`) | For n ≥ 3 and a word with fewer than m negative letters, given `BraidGroupCenter`. |
| Section 5.3, genus and volume | replaced | inside `positive_braid_witnesses_C` (`PositiveWitnesses`) | The number of full twists is a multiple of an even M and at least the length of the whole word, and the constant that bounds g by k differs from the text. |
| Section 5.3, values at z ≠ −1 | replaced | inside `positive_braid_witnesses_C` (`PositiveWitnesses`) | For z ≠ 1 as in the text, with `jonesEvalKnot_eq_of_tlCellRep_eq`. For z = 1 Lean uses V_K(1) = 1 (`jonesEvalKnot_one_of_braid` in `HeckeHomfly`). |
| Section 5.3, value at −1 | replaced | inside `positive_braid_witnesses_C` (`PositiveWitnesses`) | From the replacements of Lemmas 5.1 and 5.2 above. |
| (C) | proved | `positive_braid_witnesses_C` (`PositiveWitnesses`) | Given the 27 published theorems of its statement. |
| The determinant of the closure of σ₁σ₂σ₃Δ₄^{2m} for m from −6 to 6 | not formalized | | |

## Section 6, proof of (D)

| Step of the written proof | Status | Lean theorem and module | What Lean proves |
|---|---|---|---|
| The case b ≤ 3 | proved | `whole_alexander_dichotomy_D` (`AlexanderBurau`), first part | Given the 28 published theorems of its statement. |
| ker Ψ meets the centre only in 1 | proved | `burauKer_inf_center_eq_bot` (`BraidBasics`) | For n ≥ 3, given `BraidGroupCenter`. Lean uses determinants of Burau matrices instead of ψ(Δ²) = tⁿI. |
| Equal Burau matrices give equal Alexander polynomials | proved | `halex_eq` inside `not_hypBdd_alexanderFibre_of_burauKer_noncent` (`AlexanderBurau`), using `alexanderPoly_unique_of_span_eq`, `laurentInvert_alexanderOfHOMFLY` and `laurentEvalOne_alexanderOfHOMFLY` (`HeckeHomfly`) | For single-cycle words of the same strand count n ≥ 2, `burau_minors_span_eq` (`BurauTrace`) gives equality of the ideals. Symmetry and normalization give equality of the polynomials, and `HOMFLYIsotopyInvariance` gives equality for the represented knots. |
| (6.1) | proved | private `not_hypBdd_alexanderFibre_of_burauKer_noncent` (`AlexanderBurau`) | For n ≥ 3 and an oriented knot J of index ≤ n, a kernel not contained in the centre gives an unbounded Alexander fibre at n, given the 21 hypotheses of (A), `MarkovBraidStabilization` and `HOMFLYIsotopyInvariance`. For a nontrivial kernel, noncentrality follows from `burauKer_inf_center_eq_bot` with `BraidGroupCenter`. |
| Ψ(ω) = I for the 122-letter conjugate of Bigelow's word | proved | `burauWordMat_bigelowOmega`, `bigelowOmega_mem_burauKer` (`BigelowBraid`) | By computation in the kernel of Lean. |
| ω ≠ 1, and ker Ψ ≠ 1 for n ≥ 5 | replaced | `lemma_6_1_burauKer_not_le_center` (`BigelowBraid`) | For n ≥ 5, ker Ψ is not contained in the centre, given `BraidGroupCenter`. Lean shows that the two factors of the commutator ω do not commute on the module W_{n,n−4} over ℤ/11 with A = 2. It does not compute in H₅(q), and does not prove that B₅ → Bₙ is injective. |
| The case b ≥ 5 | replaced | `whole_alexander_dichotomy_D` (`AlexanderBurau`), second part | The same statement. Lean applies (6.1) with b strands, where the text uses max{5, b(J)} strands. |
| The case b = 4 | proved | `whole_alexander_dichotomy_D` (`AlexanderBurau`), third part | Given the 28 published theorems of its statement. |

## Section 7, computations

| Step of the written proof | Status | Lean theorem and module | What Lean proves |
|---|---|---|---|
| The three computations the proof relies on | replaced | `lemma_3_5_heWord4_mem_heckeKer`, `lemma_3_5_heWord4_not_mem_center` (`HeckeHomfly`), `lemma_4_1_b_const_bound` (`ThreeBraids`), `burauWordMat_bigelowOmega`, `lemma_6_1_burauKer_not_le_center` (`BigelowBraid`) | Lean checks the Hecke action on functions for h_e and uses a Temperley–Lieb module for the noncentrality argument for the conjugate of Bigelow’s braid. The constant and the Burau matrix computations are proved as above. The two theorems on noncentral elements assume `BraidGroupCenter`. Lean relies on no outside program. |
| Tests of general statements on small cases | not formalized | | Lean does not repeat these tests. |

The conjunction of (A) to (D) is `braid_normal_subgroups_volume_dichotomy` in `AlexanderBurau`, given all 33 published
theorems.
