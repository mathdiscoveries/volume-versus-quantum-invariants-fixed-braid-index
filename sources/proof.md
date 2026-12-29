# Proof: normal subgroups of braid groups, hyperbolic volume, and knots with equal quantum invariants

> This package omits the external script described here. It includes `compute.py`.

## The statement

B_n is the braid group with generators σ_1,...,σ_{n−1}. The closure of a braid joins corresponding endpoints. The exponent sum e sends each σ_i to 1. P_n is the pure braid group. Δ²=(σ_1...σ_{n−1})^n is the full twist; for n≥3 it generates the centre. The braid index b(K) is the least number of strands of a braid closing to K. A positive braid is a word in the σ_i without inverses. g is the Seifert genus, u the unknotting number, and det(K)=|Δ_K(−1)|=|V_K(−1)|. A knot is hyperbolic if its complement has a complete finite-volume hyperbolic metric, and vol is that volume. A family has bounded volume if the volumes of its hyperbolic members are bounded.

HOMFLY is normalized by P(unknot)=1 and a^(−1)P(L_+)−aP(L_−)=zP(L_0), z=q−q^(−1). Thus V_K(t) is P_K at a=t, q=t^(1/2); the sl_N polynomial is P_K at a=q^N; and the Alexander polynomial is P_K at a=1, q²=t. In particular the slice q²=−1 contains the determinant. The Hecke algebra H_n(q) is the quotient of the group algebra of B_n by (σ_i−q)(σ_i+q^(−1))=0. The Temperley–Lieb algebra TL_n(A) has generators E_i with E_i²=δE_i, δ=−A²−A^(−2), and σ_i=A+A^(−1)E_i, t=A^(−4).

A ribbon fusion category is a semisimple ribbon category with finitely many simple objects and simple unit; examples are those giving coloured Jones values at roots of unity. A rational Vassiliev invariant of order ≤v is one whose alternating extension vanishes on knots with v+1 double points.

B_n modulo its centre embeds in the mapping class group of the sphere with n+1 punctures, as mapping classes fixing one preferred puncture p (the boundary of the disk). A pseudo-Anosov class preserves a transverse pair of measured foliations h^+, h^−, stretching one and shrinking the other. The curve graph has essential simple closed curves as vertices and edges for disjointness (minimal intersection for four punctures, giving the Farey graph). The stable translation length is τ(f)=lim d(x,f^k x)/k. The mapping torus of a braid is the complement of its closure together with the braid axis. On the cusp of the axis let λ be the boundary of the fibre. The height of the cusp is its area divided by the length of λ.

Additional conventions: word length in B_n is measured in the generators σ_1^{±1},...,σ_{n−1}^{±1}; r≥0 is an integer (for r=0 the empty intersection of subgroups is B_n); log denotes the natural logarithm; a link L⊂S^3 (in particular a braid closure in (A), which may have multiple components) is hyperbolic if S^3−L admits a complete finite-volume hyperbolic metric, with volume vol(L); a fibre of an invariant I on a class of knots is the set of knots in the class sharing a given value of I (and is unbounded if its hyperbolic members have unbounded volume); the unreduced Burau representation Ψ: B_n→GL_n(Z[t,t^{−1}]) sends σ_i to the identity outside rows and columns i,i+1 and to the block ((1−t,t),(1,0)) on rows and columns i,i+1 (over Q(t) it splits into the reduced Burau representation and a trivial 1-dimensional summand, with the same kernel).

(A) Kernel principle. Let n≥3 and let N_1,...,N_r be normal subgroups of the braid group B_n, none contained in the centre. For every β∈B_n there are constants c,C>0 and k_0, and pure braids h_k∈N_1∩...∩N_r of exponent sum 0 and word length at most Ck, such that for every k≥k_0 and every integer m the closure of h_k β Δ^(2m) is hyperbolic with volume at least ck. The constants do not depend on m.

(B) Sharp dichotomy. Fix a finite set Q of roots of unity with 1,−1∉Q, an integer v≥0, a finite set R of pairs (ribbon fusion category over C, simple object of it), and a finite set F of finite groups. Let I(K) consist of: the whole one-variable Laurent polynomials P_K(a,q), q∈Q (HOMFLY polynomial with z=q−q^(−1) and a free); all rational Vassiliev invariants of K of order ≤v; the Reshetikhin–Turaev invariants of K for the pairs in R, normalized to be framing independent; and the numbers |Hom(π_1(S^3−K),G)|, G∈F. For every integer b≥1 the following are equivalent: (i) every fibre of I on knots of braid index ≤b has bounded hyperbolic volume; (ii) the fibre of the unknot has bounded hyperbolic volume; (iii) b≤2, or b=3 and q²=−1 for some q∈Q. In the case b=3 with q²=−1, every hyperbolic knot K of braid index 3 satisfies vol(K)<15.3·log(det(K)+2). If no q∈Q has q²=−1 and b≥3, then every nonempty fibre is unbounded. If some q∈Q has q²=−1 and b≥4, then the fibre of every knot of braid index ≤4 is unbounded.

(C) Positive witnesses. Let S be a finite set of roots of unity, J a knot, and an integer n≥max{3,b(J)}. Assume that −1∉S, or that n≥5 is odd, or that n=4 and J is the unknot. Then there are c>0 and hyperbolic knots K_j, closures of positive braids and of braid index exactly n, with V_{K_j}(z)=V_J(z) for all z∈S, u(K_j)=g(K_j)→∞ and vol(K_j)≥c·g(K_j).

(D) Whole Alexander polynomial. On knots of braid index ≤b, every fibre of the full Alexander polynomial has bounded volume if b≤3, and every nonempty fibre has unbounded volume if b≥5. If b=4 and even one nonempty fibre has bounded volume, then the Burau representation of B_4 is faithful.

All four parts are proved below: (A) in Section 2, (B) in Section 4, (C) in Section 5, (D) in Section 6. Section 1 lists the published theorems that are used, with their hypotheses. Here the external script denotes the original verification script. The companion paper supplies `compute.py` for the three computations used in its proofs and the two tests in Section 8. No human mathematician has yet refereed the proof.

## 0. Notation

* [u,v] = uvu⁻¹v⁻¹. NC(g) is the normal closure of g in B_n. γ_k(H) is the lower central series, γ_1(H) = H. 𝒵 = Z(B_n) = ⟨Δ²⟩ for n ≥ 3. For r ≤ n, Δ_r² = (σ_1⋯σ_{r−1})^r is the full twist on the first r strands, regarded in B_n. cl(γ) is the closure of γ.
* σ_i is the positive crossing, so cl(ασ_iτ), cl(ασ_i⁻¹τ), cl(ατ) is a skein triple L_+, L_−, L_0. (The other convention replaces all closures by mirror images. This preserves hyperbolicity, volume, braid index, g, u and det, and replaces finite sets of roots of unity by finite sets of roots of unity.)
* φ = (1+√5)/2, and v_8 = 3.6638… is the volume of the regular ideal octahedron (four times Catalan's constant).
* Σ = S_{0,n+1} is the sphere with n+1 punctures, p the preferred one, Mod(Σ) the group of isotopy classes of orientation-preserving homeomorphisms, and G the subgroup of classes fixing p. A *curve* is an isotopy class of simple closed curves with at least two punctures on each side. T_a is the Dehn twist about a.
* PMF is the space of projective classes of measured foliations on Σ (up to isotopy and Whitehead moves). A curve a, with counting measure, gives a point [a] of PMF; distinct curves give distinct points. F is *minimal* if i(F,a) ≠ 0 for every curve a. Two foliations are *topologically equivalent* if they agree after forgetting the measures.
* C is the curve graph of Σ, with path metric d. A is the graph whose vertices are the isotopy classes of essential arcs from puncture to puncture with at least one end at p, joined when they have disjoint representatives (common end punctures are allowed); its path metric is d_A.
* The letter A denotes this arc graph in Section 2, an abelian group in Section 5.1 and the variable of the Kauffman bracket in Sections 5.2 and 5.3. Z always denotes the integers, 𝒵 the centre of B_n.
* For an isometry g of a metric space, τ(g) = lim d(x,g^k x)/k. The limit exists by subadditivity, does not depend on x, equals inf_k d(x,g^k x)/k, and is invariant under conjugation and inversion. On C it is written τ, on A it is written d̄.

## 1. Published results used

The statements of [FS], [FKP1], [FKP2], [Kl], [MM] and the conjugate of Bigelow's braid in Section 6 were compared with the arXiv versions. The others are quoted from the standard references named.

**[Br]** (Farb–Margalit, *A Primer on Mapping Class Groups*, Ch. 9 and Prop. 3.19.) For n ≥ 3 there is a surjection B_n → G with kernel 𝒵, sending σ_i to the half twist exchanging punctures i, i+1. Thus σ_i² goes to a Dehn twist, and for n ≥ 4, Δ_3² goes to the Dehn twist about a curve around punctures 1,2,3. All Dehn twists of Σ lie in G. If γ has image g, the complement of cl(γ) and its axis is the mapping torus M_g; the boundary λ of the fibre at p is the longitude of the axis, and the meridian of the axis meets λ once.

**[NT]** (Thurston; Fathi–Laudenbach–Poénaru, Exposés 9, 11, 12.) PMF is compact Hausdorff and Mod(Σ) acts on it continuously, with g[a] = [g(a)]. A class is periodic, reducible (it permutes a non-empty finite set of disjoint curves) or pseudo-Anosov, and a pseudo-Anosov class is neither of the first two. A pseudo-Anosov f has two distinct fixed points F_f^+, F_f^− in PMF, represented by minimal, uniquely ergodic foliations, with f^k[a] → F_f^+ and f^{−k}[a] → F_f^− for every curve a.

Immediate consequences: F^±_{f⁻¹} = F^∓_f; F^±_{gfg⁻¹} = gF^±_f; if g commutes with f then gF_f^± = F_f^±; a pseudo-Anosov class fixes no curve; F_f^± is not of the form [a].

**[Tw]** (FLP, Exposé 4, appendix.) If i(F,a) ≠ 0, then T_a^j F → [a] in PMF as j → ∞.

**[PA]** (Thurston, Penner; Farb–Margalit Thm 14.1.) If a, b fill Σ then T_aT_b⁻¹ is pseudo-Anosov. S_{0,m} has filling pairs for m ≥ 4. So G contains pseudo-Anosov classes for n ≥ 3.

**[Cu]** (Farb–Margalit §3.4 and Prop. 2.7.) For m ≥ 5 a class in Mod(S_{0,m}) fixing every curve is trivial. Mod(S_{0,4}) is the semidirect product of PSL(2,Z) with a group (Z/2)² acting simply transitively on the four punctures; the curves are the slopes Q∪{1/0}, on which PSL(2,Z) acts as usual and (Z/2)² trivially, and only (Z/2)² fixes every curve. A non-trivial element of (Z/2)² moves p. So for all n ≥ 3 *an element of G fixing every curve is trivial.*

**[MM]** (Masur–Minsky, *Geometry of the complex of curves I*, Thm 1.1 and, for non-sporadic surfaces, Prop. 4.6 of the journal version = Prop. 3.6 of arXiv:math/9804098.) C is connected and Gromov hyperbolic, the Farey graph for S_{0,4} included. If Σ is not sporadic, here n ≥ 4, then τ(f) > 0 for every pseudo-Anosov f. (The case n = 3 is Lemma 2.0.)

**[Kl]** (Klarreich, arXiv:1803.10339, Thms 1.3 and 1.4; Section 4 there includes the Farey graph.) The Gromov boundary of C is the set of topological equivalence classes of minimal foliations. If vertices α_k converge to the boundary point F, every accumulation point of ([α_k]) in PMF is topologically equivalent to F.

**[Hyp]** (Thurston.) The mapping torus of a pseudo-Anosov class is hyperbolic of finite volume.

**[FS]** (Futer–Schleimer, arXiv:1108.5748, Thm 1.5.) Let F be a connected orientable surface without boundary, χ(F) < 0, with a preferred puncture p, and ψ an orientation-preserving pseudo-Anosov homeomorphism fixing p. In M_ψ let 𝒞 be the maximal cusp *for the end p alone* (the closure of the largest embedded open horocusp about that end), λ the slope encircling p in the fibre. Then

area(∂𝒞) > d̄(ψ)/(450 χ(F)⁴),  area(∂𝒞)/length(λ) > d̄(ψ)/(536 χ(F)⁴).

F may have other punctures; that is why arcs with only one end at p are allowed in A.

**[FKP1]** (Futer–Kalfagianni–Purcell, arXiv:math/0612138, Thm 1.1.) Let M be complete hyperbolic of finite volume, let disjoint horoball neighbourhoods of *some subset* of the cusps be given, with slopes on their boundaries of length at least ℓ > 2π. If the filled manifold satisfies geometrization, it is hyperbolic with volume at least (1−(2π/ℓ)²)^{3/2} vol(M). (Geometrization holds by Perelman; if a cusp remains, the filled manifold is Haken and Thurston's theorem suffices.)

**[FKP2]** (Futer–Kalfagianni–Purcell, arXiv:0808.2716, Thms 5.1, 5.5, 5.6.) Let C_3 = (σ_1σ_2)³. By Schreier each w∈B_3 is conjugate to exactly one of: C_3^kσ_1^{p_1}σ_2^{−q_1}⋯σ_1^{p_s}σ_2^{−q_s} with s, p_i, q_i ≥ 1 ("generic"); C_3^kσ_1^p; C_3^kσ_1σ_2; C_3^kσ_1σ_2σ_1; C_3^kσ_1σ_2σ_1σ_2. cl(w) is hyperbolic if and only if w is generic and not conjugate to any σ_1^pσ_2^q; and then vol(cl(w)) < 4v_8 s.

**[Bu]** (Burau; Birman, *Braids, Links, and Mapping Class Groups*, §3.3.) If cl(γ) is a knot K, the (n−1)×(n−1) minors of Ψ(γ)−I generate the ideal (Δ_K(t)). Over Q(t), Ψ is the sum of the reduced representation ψ and a trivial line; ψ(Δ²) = tⁿI; and det(I−ψ(γ)) = ±t^j(1+t+⋯+t^{n−1})Δ_K(t). For n = 3, t = −1, in a suitable basis ψ(σ_1) = R = (1 1; 0 1), ψ(σ_2) = L⁻¹ with L = (1 0; 1 1).

**[Co]** (Fox; Przytycki, *3-coloring and other elementary invariants of knots*.) For a diagram of a knot K and an abelian group A, an A-colouring assigns elements of A to the arcs so that at each crossing twice the over-colour is the sum of the under-colours. The colourings form a group isomorphic to A ⊕ Hom(H_1(X_2(K)), A), X_2(K) the double branched cover, and |H_1(X_2(K))| = det(K), an odd number.

**[Pos]** (Stallings 1978 for fibredness, hence genus; Rudolph 1983 and 1993 with Kronheimer–Mrowka for u = g; Franks–Williams, *Braids and the Jones polynomial*, Trans. AMS 303 (1987), Cor. 2.4, for the braid index.) If w is a positive word in B_n whose closure is a knot K, then g(K) = u(K) = (e(w)−n+1)/2. If moreover w = Δ²w′ with w′ positive, then K has braid index exactly n.

**[TL]** (Jones; Kauffman–Lins.) Every planar diagram of TL_n (n ≥ 2) lies in TL_{n−1} or is D_1E_{n−1}D_2 with D_1, D_2 diagrams of TL_{n−1}.

Standard facts on hyperbolic spaces are quoted from Bridson–Haefliger, *Metric Spaces of Non-Positive Curvature*, III.H.

## 2. Proof of (A)

n ≥ 3 is fixed. A bar denotes images in G = B_n/𝒵.

**Lemma 2.0.** For n = 3, τ(f) > 0 for every pseudo-Anosov f.

*Proof.* C is the Farey graph, with vertices Q∪{1/0} in the circle ∂H² and edges realised as pairwise non-crossing geodesics of H², the sides of the ideal triangles of the Farey tessellation. By [Cu] f acts on C as an element T of PSL(2,Z). T has infinite order (else a power of f lies in (Z/2)², and f is periodic) and fixes no slope, so T is hyperbolic, with irrational attracting and repelling points ξ^+, ξ^−. The axis of T does not lie in one triangle of the tessellation, as its ends are irrational; so some edge e crosses it and separates ξ^+ from ξ^−. If v is an endpoint of e, no T^m v with m ≥ 1 equals v (T has no rational periodic point), and T^m v equals the other endpoint for at most one m. So there is N with e and T^{Nr}e having no common vertex for all r ≥ 1; hence the edges T^{Ns}e, s∈Z, are pairwise vertex-disjoint.

Let x be a vertex. There is k_0 such that T^k x is on the ξ^+ side of e for k ≥ k_0 and on the ξ^− side for k ≤ −k_0. So T^{Ns}e separates x from T^k x strictly whenever Ns ≥ k_0 and k−Ns ≥ k_0. A path in C from x to T^k x consists of edges that do not cross T^{Ns}e, so it contains an endpoint of T^{Ns}e. These are distinct vertices for distinct s, and there are at least (k−2k_0)/N − 1 values of s. So d(x,T^k x) ≥ (k−2k_0)/N − 2, and τ(f) ≥ 1/N. ∎

### 2.1 Gromov products

For vertices let (y|z)_x = ½(d(x,y)+d(x,z)−d(y,z)). Then 0 ≤ (y|z)_x ≤ min(d(x,y),d(x,z)), the product is 1-Lipschitz in y and in z, and

(2.1) (y|z)_x + (y|x)_z = d(x,z).

By [MM] there is δ ≥ 0 with

(2.2) (y|z)_x ≥ min{(y|u)_x,(u|z)_x} − δ for all x,y,z,u.

Changing the base point from x to x′ changes products by at most d(x,x′). (y_k) *converges at infinity* if (y_k|y_j)_x → ∞ as k,j → ∞; two such sequences define the same boundary point if (y_k|z_k)_x → ∞.

**Lemma 2.1.** Let m ≥ 1, let x_0,…,x_m be vertices and let a ≥ 0 with (x_{i−1}|x_{i+1})_{x_i} ≤ a for 0<i<m and d(x_{i−1},x_i) > 2a+2δ for all i. Then d(x_0,x_m) ≥ Σd(x_{i−1},x_i) − 2(m−1)(a+δ).

*Proof.* Claim: (x_0|x_{i+1})_{x_i} ≤ a+δ for 1 ≤ i ≤ m−1. This is clear for i = 1. If it holds for i−1, then by (2.1) (x_0|x_{i−1})_{x_i} = d(x_{i−1},x_i) − (x_0|x_i)_{x_{i−1}} > a+δ. By (2.2), a ≥ (x_{i−1}|x_{i+1})_{x_i} ≥ min{(x_{i−1}|x_0)_{x_i},(x_0|x_{i+1})_{x_i}} − δ; the first term exceeds a+δ, so the second is at most a+δ. Now d(x_0,x_{i+1}) = d(x_0,x_i)+d(x_i,x_{i+1})−2(x_0|x_{i+1})_{x_i}; sum over i. ∎

**Lemma 2.2.** Let g be an isometry, ℓ = d(x,gx), a = (gx|g⁻¹x)_x. If ℓ > 2a+2δ then τ(g) ≥ ℓ−2a−2δ > 0.

*Proof.* Apply Lemma 2.1 to x_i = g^i x; here (x_{i−1}|x_{i+1})_{x_i} = (g⁻¹x|gx)_x = a. Divide by m. ∎

**Lemma 2.3.** Let f, f′ be pseudo-Anosov, g, g′∈Mod(Σ), α, α′ vertices, y_k = gf^kα, z_k = g′f′^kα′ (k ≥ 0). If gF_f^+ ≠ g′F_{f′}^+ in PMF, then sup_k (y_k|z_k)_x < ∞ for each x.

*Proof.* (i) Put c = τ(f) > 0 ([MM], Lemma 2.0). Then c|k−j| ≤ d(f^kα,f^jα) ≤ |k−j|d(α,fα), so joining consecutive points by geodesics gives a quasi-geodesic ray. Stability of quasi-geodesics (Bridson–Haefliger III.H.1.7) holds in every hyperbolic geodesic space, without local compactness. So there is R such that, for j ≤ k, f^jα is within R of a point q on a geodesic from α to f^kα. Hence (f^jα|f^kα)_α ≥ (q|f^kα)_α − R = d(α,q) − R ≥ cj − 2R. So (f^kα), and with it (y_k), converges at infinity; likewise (z_k). Let ξ, ξ′ be the limits.

(ii) In PMF, y_k → gF_f^+ and z_k → g′F_{f′}^+ by [NT] and continuity. By [Kl], gF_f^+ is topologically equivalent to the foliation ξ, and g′F_{f′}^+ to ξ′.

(iii) Suppose the supremum is infinite, and choose k_i → ∞ with (y_{k_i}|z_{k_i})_x → ∞ (each single product is finite). By (2.2) twice, (y_k|z_k)_x ≥ min{(y_k|y_{k_i})_x,(y_{k_i}|z_{k_i})_x,(z_{k_i}|z_k)_x} − 2δ → ∞ as k, i → ∞. So ξ = ξ′, and gF_f^+, g′F_{f′}^+ are topologically equivalent. Both are uniquely ergodic, so they have proportional measures and are the same point of PMF, a contradiction. ∎

**Lemma 2.4.** If g∈Mod(Σ) and τ(g) > 0 then g is pseudo-Anosov.

*Proof.* A periodic class has bounded orbits. If g is reducible, some g^m, m ≥ 1, fixes a curve, so τ(g) = τ(g^m)/m = 0. ∎

### 2.2 Normal subgroups

**Lemma 2.5.** Every non-trivial normal subgroup H of G contains a pseudo-Anosov class.

*Proof.* Let 1 ≠ w∈H.

*Step 1: some pseudo-Anosov f∈G has wF_f^+ ≠ F_f^+ and wF_f^− ≠ F_f^−.* Suppose not. Fix a pseudo-Anosov f_0∈G and a curve a. For j ≥ 0, f_j = T_a^jf_0T_a^{−j}∈G has fixed points T_a^jF_{f_0}^±, and w fixes at least one of them. So for one sign ε, w fixes T_a^jF_{f_0}^ε for infinitely many j. By [Tw] these points tend to [a], because F_{f_0}^ε is minimal. By continuity w[a] = [a], so w(a) = a. As a was arbitrary, w = 1 by [Cu], a contradiction.

*Step 2.* Fix f from Step 1 and a vertex x. Put f_1 = wfw⁻¹, f_2 = f⁻¹, u_k = f_1^kf_2^k = w·(f^kw⁻¹f^{−k})∈H, and t = τ(f) = τ(f_1) = τ(f_2) > 0. We show τ(u_k) > 0 for large k, which suffices by Lemma 2.4. Recall d(x,f_i^{±k}x) ≥ kt.

Let b_k = (f_1^{−k}x|f_2^kx)_x. As f_1^{−k}x = w(f⁻¹)^k(w⁻¹x), f_2^kx = (f⁻¹)^kx and wF_f^− ≠ F_f^−, Lemma 2.3 gives b := sup b_k < ∞. So

ℓ_k := d(x,u_kx) = d(f_1^{−k}x,f_2^kx) = d(x,f_1^{−k}x)+d(x,f_2^kx)−2b_k ≥ 2kt−2b.

Let p_k = u_kx, q_k = u_k⁻¹x = f_2^{−k}f_1^{−k}x. Since d(p_k,f_1^kx) = d(x,f_2^kx) and d(q_k,f_2^{−k}x) = d(x,f_1^{−k}x),

(p_k|f_1^kx)_x = ½(ℓ_k+d(x,f_1^kx)−d(x,f_2^kx)) = d(x,f_1^kx)−b_k ≥ kt−b,
(q_k|f_2^{−k}x)_x = ½(ℓ_k+d(x,f_2^{−k}x)−d(x,f_1^{−k}x)) = d(x,f_2^kx)−b_k ≥ kt−b.

Also f_1^kx = wf^k(w⁻¹x), f_2^{−k}x = f^kx and wF_f^+ ≠ F_f^+, so B := sup_k (f_1^kx|f_2^{−k}x)_x < ∞. By (2.2) twice,

B ≥ min{(f_1^kx|p_k)_x,(p_k|q_k)_x,(q_k|f_2^{−k}x)_x} − 2δ.

If kt−b > B+2δ, the middle term is the minimum, and a_k := (p_k|q_k)_x ≤ B+2δ. Then ℓ_k−2a_k−2δ ≥ 2kt−2b−2B−6δ > 0 for large k, and Lemma 2.2 applies to u_k. ∎

**Lemma 2.6.** Let φ_0, f∈G be pseudo-Anosov and a a curve. Then φ_0 does not fix all the points T_a^jF_f^+, j ≥ 0.

*Proof.* Otherwise it fixes their limit [a], so φ_0(a) = a, against [NT]. ∎

**Lemma 2.7.** If N′, N″ are normal subgroups of B_n, neither contained in 𝒵, then N′∩N″ is not contained in 𝒵.

*Proof.* By Lemma 2.5 the images of N′, N″ in G contain pseudo-Anosov classes f, φ_0. If N′∩N″ ⊂ 𝒵, then [N′,N″] ⊂ 𝒵, so the images commute elementwise. For a curve a, T_a^jfT_a^{−j} is in the image of N′, commutes with φ_0, and so φ_0 fixes T_a^jF_f^+ for all j ≥ 0, against Lemma 2.6. ∎

**Lemma 2.8.** Let H be a non-trivial normal subgroup of G and b∈G. Then H contains a pseudo-Anosov h with bF_h^+ ≠ F_h^−.

*Proof.* Suppose bF_h^+ = F_h^− for all pseudo-Anosov h∈H. The set Y = {F_h^+ : h∈H pseudo-Anosov} is non-empty and G-invariant. For g∈G,

b(gF_h^+) = bF^+_{ghg⁻¹} = F^−_{ghg⁻¹} = gF_h^− = g(bF_h^+),

so b⁻¹g⁻¹bg fixes every point of Y. The set K of elements of G fixing Y pointwise is a normal subgroup. If K ≠ 1, it contains a pseudo-Anosov φ_0 by Lemma 2.5; for a pseudo-Anosov f∈H and a curve a, φ_0 fixes all T_a^jF_f^+ = F^+ of T_a^jfT_a^{−j}∈H, against Lemma 2.6. So K = 1, and b commutes with all of G. Then b commutes with some pseudo-Anosov f∈H, and bF_f^+ = F_f^+ ≠ F_f^−, a contradiction. ∎

### 2.3 From arcs to curves

For a vertex v of A let N(v) be a regular neighbourhood in the sphere of the arc and its end punctures, and π(v) the set of components of ∂N(v) that are curves.

* If v joins p to u ≠ p, N(v) is a disc containing two punctures, with n−1 ≥ 2 punctures outside; π(v) has one element.
* If v is a loop at p, its two sides contain sets P_1, P_2 of other punctures, both non-empty since v is essential, |P_1|+|P_2| = n ≥ 3. ∂N(v) consists of a circle around each P_i; it is a curve exactly when |P_i| ≥ 2, since the other side contains p and the other set. So π(v) has one or two elements, and two elements are disjoint.

Thus π(v) ≠ ∅, any two of its elements are at distance ≤ 2, and π(gv) = gπ(v) for g∈G.

**Lemma 2.9.** If v, v′ are adjacent in A, every element of π(v) is at distance ≤ 2 in C from every element of π(v′). Hence τ(g) ≤ 2d̄(g) for g∈G.

*Proof.* Take v, v′ disjoint except for common end punctures. Let V be the set of their end punctures, p∈V, 1 ≤ |V| ≤ 3.

*Case n ≥ 4.* Let N be a regular neighbourhood of the union of the arcs and V. The union is connected, with |V| vertices and 2 edges, so N is a sphere with 4−|V| open discs D_i removed. The discs contain the other n+1−|V| > 4−|V| punctures, so some D_i contains two of them. ∂D_i is a curve: the other side contains V, which suffices if |V| ≥ 2; if |V| = 1, both arcs are loops at p, and each of the three discs contains a puncture, because the loops are essential and not isotopic. So the other side contains p and at least two more punctures. The curve ∂D_i is disjoint from (or equal to) every element of π(v)∪π(v′), as these can be drawn in N. So the distance is at most 2.

*Case n = 3.* Take N(v) as the union of discs of radius ε about the end punctures and a thin band along v, and N(v′) as the union of discs of radius 2ε and a thinner band. The bands are disjoint outside the discs. Then ∂N(v) meets ∂N(v′) only where the band of v crosses a circle of radius 2ε about a common end puncture: two points for each end of v there. As v has two ends (possibly both at p), there are at most 4 points in all. So an element of π(v) and one of π(v′) have intersection number at most 4. Slopes r/s, r′/s′ on S_{0,4} have intersection number 2|rs′−r′s|, so |rs′−r′s| ≤ 2. If it is 0 or 1 the distance is 0 or 1. If it is 2, move the slopes by SL(2,Z) to 1/0 and r/2 with r odd; both are adjacent to ((r−1)/2)/1. So the distance is at most 2.

*Consequence.* Let v∈A, c∈π(v), and v = v_0,…,v_m = g^kv a shortest path in A. If m ≥ 1, choose c_i∈π(v_i) with c_0 = c, c_m = g^kc∈π(g^kv); then d(c,g^kc) ≤ 2m. If m = 0, both c and g^kc are in π(v) and d(c,g^kc) ≤ 2. So d(c,g^kc) ≤ 2d_A(v,g^kv)+2 in all cases. Divide by k and let k → ∞. ∎

### 2.4 The theorem

**Theorem A.** Let N_1,…,N_r (r ≥ 0) be normal subgroups of B_n not contained in 𝒵, and β∈B_n. There are a pure braid h∈N_1∩⋯∩N_r with e(h) = 0 and constants c > 0, k_0 such that for all k ≥ k_0 and m∈Z the closure of h^kβΔ^{2m} is hyperbolic with volume at least ck.

This gives (A) with h_k = h^k and C the length of a word for h.

*Proof.* P_n and [B_n,B_n] = ker e are normal and not contained in 𝒵: they contain σ_1², whose image is a Dehn twist, and σ_1σ_2⁻¹, whose image permutes the punctures non-trivially. By Lemma 2.7 and induction, N = N_1∩⋯∩N_r∩P_n∩ker e is not contained in 𝒵. By Lemma 2.8 for H = N̄ and b = β̄ there is h∈N with h̄ pseudo-Anosov and β̄F^+ ≠ F^−, where F^± = F^±_{h̄}.

*Translation length.* Let g_k = h̄^kβ̄, the image of h^kβΔ^{2m} for every m. Fix a vertex x; t = τ(h̄) > 0, D = d(x,β̄x). Then ℓ_k := d(x,g_kx) ≥ d(x,h̄^kx)−D ≥ kt−D, and (g_kx|h̄^kx)_x ≥ d(x,h̄^kx)−D ≥ kt−D. The sequences h̄^kx and β̄⁻¹(h̄⁻¹)^kx tend in PMF to F^+ and β̄⁻¹F^−, which differ. So B := sup_k (h̄^kx|β̄⁻¹h̄^{−k}x)_x < ∞ by Lemma 2.3. With a_k = (g_kx|g_k⁻¹x)_x and g_k⁻¹ = β̄⁻¹h̄^{−k}, (2.2) gives B ≥ min{(h̄^kx|g_kx)_x,a_k}−δ, so a_k ≤ B+δ once kt−D > B+δ. By Lemma 2.2, for all large k,

τ(g_k) ≥ kt−D−2B−4δ > 0.

So g_k is pseudo-Anosov (Lemma 2.4), and d̄(g_k) ≥ ½(kt−D−2B−4δ) by Lemma 2.9. Choose k_0 ≥ 1 such that for k ≥ k_0 all this holds and

(2.3) d̄(g_k) ≥ kt/4 ≥ 13·536(n−1)⁴.

*Geometry.* Let k ≥ k_0. M_k := M_{g_k} is hyperbolic by [Hyp]. Apply [FS] with F = Σ, χ(Σ) = 1−n, and the puncture p, which g_k fixes. Let 𝒞 be the maximal cusp of the axis. Then area(∂𝒞) > d̄(g_k)/(450(n−1)⁴) and H := area(∂𝒞)/length(λ) > 13. If a slope s meets λ once, then length(s) ≥ H: in the universal cover of ∂𝒞, a closed geodesic of class s joins two neighbouring lines parallel to λ through lattice points, and these are at distance H. The open horocusp is embedded, and its volume is half the area of its boundary, so vol(M_k) ≥ ½area(∂𝒞).

*Filling.* Let m∈Z. By [Br] the complement of cl(h^kβΔ^{2m}) and its axis is the mapping torus of the same class g_k, so it is identified with M_k by a homeomorphism preserving fibres and λ. S³−cl(h^kβΔ^{2m}) is the filling of the axis cusp of M_k along the meridian of that axis, a slope s_m meeting λ once. So length(s_m) ≥ H > 13 on ∂𝒞, for every m. Move the boundary torus inwards by ε > 0 with 13e^{−ε} ≥ 4π (possible as 13 > 4π = 12.56…). This gives a genuine embedded horoball neighbourhood of that one cusp, on which s_m has length at least 4π. All other cusps, those of the components of the closed braid, stay unfilled; [FKP1] allows this, and the filled manifold satisfies geometrization. So cl(h^kβΔ^{2m}) is hyperbolic, with volume at least

(3/4)^{3/2}vol(M_k) ≥ (3/4)^{3/2}·½·(kt/4)/(450(n−1)⁴) = ck, c = (3/4)^{3/2}t/(3600(n−1)⁴).

Neither k_0 nor c depends on m. ∎

**Remark (the hypotheses are needed).** (1) For n = 3, h = σ_1^{12}σ_2^{−12}, β = σ_1σ_2, one has σ_1σ_2σ_1^{12} = σ_2^{12}σ_1σ_2, so hβ = σ_1^{12}βσ_1^{−12} closes to the unknot. This h is admissible in the proof: with x = 6+√37, F_h^+ and F_h^− are the lines spanned by (x,1) and (1,−x), and β̄ sends (x,1) to (1,1−x). So k_0 = 1 is not always possible for the chosen h. (2) For N_1 = 𝒵 the available braids give Δ^{2m}σ_1σ_2 = (σ_1σ_2)^{3m+1}, which closes to the torus knot T(3,3m+1). (3) For n = 3, h = σ_1²σ_2^{−2} and β = Δ, the image M = (5 2; 2 1) of h is symmetric and the image J = (0 1; −1 0) of Δ satisfies JMJ⁻¹ = M⁻¹. So (M^kJ)² = −I for all k, every g_k is periodic, and by [FKP2] no closure cl(h^kΔ^{2m+1}) is hyperbolic. Here β̄F_h^+ = F_h^−, the case Lemma 2.8 avoids.

## 3. Subgroups that the invariants do not see

**Lemma 3.1.** Let q∈C, q∉{0,1,−1}, z = q−1/q, and let I_q be the ideal of C[B_n] generated by the (σ_i−q)(σ_i+1/q), so H_n(q) = C[B_n]/I_q. If h−1∈I_q and e(h) = 0, then P_{cl(hβ)}(a,q) = P_{cl(β)}(a,q) for all β∈B_n.

*Proof.* The HOMFLY polynomial of a link lies in Z[a^{±1},z^{±1}] and z ≠ 0, so P_L(a,q)∈C[a^{±1}] is defined for every link. Put X(γ) = a^{−e(γ)}P_{cl(γ)}(a,q) and extend linearly to C[B_n]. The skein relation times a^{−e(ατ)} reads X(ασ_iτ)−X(ασ_i⁻¹τ) = zX(ατ), that is X(ασ_i⁻¹(σ_i−q)(σ_i+1/q)τ) = 0, since (x−q)(x+1/q) = x²−zx−1. These elements span I_q, so X(I_q) = 0. Now (h−1)β∈I_q and e(hβ) = e(β). ∎

**Lemma 3.2.** Let n ≥ 2 and let q be a root of unity of order d, q² ≠ ±1. Then h−1∈I_q for all h∈NC(σ_1^{2d}).

*Proof.* q ≠ −1/q are two roots of x^{2d}−1, so (x−q)(x+1/q) divides x^{2d}−1 and σ_1^{2d}−1∈I_q. {g : g−1∈I_q} is the kernel of B_n → H_n(q)^×. ∎

**Lemma 3.3.** Let 𝒟 be a ribbon fusion category over C. (a) The twist θ_i of every simple object X_i is a root of unity. (b) For a simple object V there is m_V ≥ 1 such that RT_V(cl(hβ)) = RT_V(cl(β)) for all integers n ≥ 2, all β∈B_n with knot closure, and all pure h∈NC(σ_1^{2m_V}) with e(h) = 0.

*Proof.* (a) (Vafa's determinant argument; it does not need the category to be modular.) Let c denote the braiding, N_{ij}^r = dim Hom(X_r,X_i⊗X_j). For simple A, B, C let Y = A⊗B⊗C. The identity (σ_1σ_2)³ = σ_1²·(σ_2σ_1²σ_2⁻¹)·σ_2² and the balancing axiom θ_{U⊗W} = c_{W,U}c_{U,W}(θ_U⊗θ_W) give

θ_Aθ_Bθ_C·θ_Y = (θ_{A⊗B}⊗1)∘κ∘(1⊗θ_{B⊗C}),

up to the order of the three factors, where κ is the conjugate of θ_{A⊗C}⊗1_B∈End(A⊗C⊗B) by an isomorphism A⊗B⊗C → A⊗C⊗B built from the braiding of B and C. (On both sides each scalar θ_A, θ_B, θ_C occurs squared, times the full twist on three strands.) Take determinants of the induced maps on Hom(X_l,Y), of dimension N. Since θ acts on the X_r-isotypic part of an object by θ_r,

(θ_lθ_Aθ_Bθ_C)^N = ∏_r θ_r^{N_{AB}^rN_{rC}^l + N_{AC}^rN_{rB}^l + N_{BC}^rN_{Ar}^l}.

Take A = C = X_l = X_i and B = X_i^*, so θ_B = θ_i. By duality and the braiding N_{ri}^i = N_{ir}^i = N_{ii^*}^r = N_{i^*i}^r and N_{ri^*}^i = N_{ii}^r. So with N_i = dim Hom(X_i,X_i⊗X_i^*⊗X_i) ≥ 1,

θ_i^{4N_i} = ∏_rθ_r^{a_{ir}}, a_{ir} = 2(N_{ii^*}^r)²+(N_{ii}^r)² ≥ 0.

Moreover N_i = dim End(X_i⊗X_i^*) = Σ_r(N_{ii^*}^r)² and also N_i = dim End(X_i⊗X_i) = Σ_r(N_{ii}^r)². So Σ_ra_{ir} = 3N_i. The integer matrix M = diag(4N_i)−(a_{ir}) is strictly diagonally dominant: 4N_i−a_{ii} > 3N_i−a_{ii} = Σ_{r≠i}a_{ir}. So D = det M ≠ 0, and ∏_rθ_r^{M_{ir}} = 1 for all i gives θ_i^D = 1 by multiplying with the adjugate matrix.

(b) B_n acts on V^{⊗n} by ρ_n, σ_i acting by c_{V,V} on factors i,i+1. The closed braid diagram has framing e(β), so RT_V(cl(β)) = θ_V^{−e(β)}qtr(ρ_n(β)), up to a normalizing constant depending only on V. By balancing c_{V,V}² = θ_V^{−2}θ_{V⊗V}. As V⊗V is a direct sum of simple objects X_r and θ_{V⊗V} acts on the X_r-part by θ_r, c² is diagonalisable with eigenvalues θ_r/θ_V², roots of unity by (a). Let m_V be a common multiple of their orders. Then ρ_n(σ_i^{2m_V}) = 1, so ρ_n(h) = 1 and ρ_n(hβ) = ρ_n(β), while e(hβ) = e(β). ∎

**Lemma 3.4.** For a finite group Γ let B_n act on Γⁿ by σ_i: (…,g_i,g_{i+1},…) ↦ (…,g_ig_{i+1}g_i⁻¹,g_i,…). The kernel K_Γ is normal of finite index, and |Hom(π_1(S³−cl(hβ)),Γ)| = |Hom(π_1(S³−cl(β)),Γ)| for h∈K_Γ.

*Proof.* By Artin's theorem π_1(S³−cl(β)) = ⟨x_1,…,x_n | x_i = β(x_i)⟩ for the Artin action on the free group F_n. So Hom(π_1,Γ) is the set of fixed points of β on Hom(F_n,Γ) = Γⁿ under the action above (or its inverse, according to conventions; fixed points and kernel are the same). If h acts trivially, hβ and β have the same fixed points. ∎

**Lemma 3.5.** Let q² = −1. In B_4 put x = σ_1σ_3⁻¹, y = σ_2xσ_2⁻¹, h_e = [[[[x,y],x],x],x], a word of 124 letters (|x| = 2, |y| = 4, and the successive commutators have 12, 28, 60 and 124 letters). Then h_e−1∈I_q, e(h_e) = 0 and h_e∉𝒵. So h−1∈I_q for all h∈NC(h_e), a normal subgroup not contained in 𝒵.

*Proof.* e(h_e) = 0 since h_e is a commutator. H_4(q) has basis T_w, w∈S_4, with T_wσ_i = T_{ws_i} if the length grows, T_{ws_i}+zT_w otherwise, and σ_i⁻¹ = σ_i−z, z = 2q. Multiplying out the 124 letters over Z[q]/(q²+1) gives T_1 exactly (the external script, item (a)). The matrix Ψ(h_e) is not the identity (same item), so h_e ≠ 1. A non-trivial central element Δ^{2j} has exponent sum 12j ≠ 0, so h_e∉𝒵. ∎

(The weight cannot be lowered in this way: the external script finds that 8 of the 16 left-normed commutators of weight 4 in x, y, among them [[[x,y],x],x], are not 1 in H_4(q), while all 32 of weight 5 are. This is not used.)

**Lemma 3.6.** Let v ≥ 0, n ≥ 3. Then γ_{v+1}(P_n) is normal in B_n and not contained in 𝒵, and for h∈γ_{v+1}(P_n) and β∈B_n with knot closure, cl(hβ) and cl(β) have the same rational Vassiliev invariants of order ≤ v.

*Proof.* γ_{v+1}(P_n) is characteristic in P_n, so normal in B_n. In SL(2,Z) the images R², L⁻² of σ_1², σ_2² generate a free group of rank 2 (ping-pong), so P_3 ⊂ P_n contains a free group of rank 2 and is not nilpotent; hence γ_{v+1}(P_n) ≠ 1. For v ≥ 1 its elements have exponent sum 0, so it meets 𝒵 trivially. For v = 0 it is P_n, which contains σ_1²∉𝒵.

*Invariance* (Stanford). Let I be the augmentation ideal of Z[P_n]. From [a,b]−1 = ((a−1)(b−1)−(b−1)(a−1))a⁻¹b⁻¹, induction gives h−1∈I^{v+1} for h∈γ_{v+1}(P_n). Let J be the ideal of Z[B_n] generated by the σ_i−σ_i⁻¹. Since S_n = B_n/⟨⟨σ_i²⟩⟩, J is the kernel of Z[B_n] → Z[S_n], so I ⊂ J and h−1∈J^{v+1}. J^{v+1} is spanned by the products

(3.1) α_0(σ_{i_1}−σ_{i_1}⁻¹)α_1⋯(σ_{i_{v+1}}−σ_{i_{v+1}}⁻¹)α_{v+1}, α_j∈B_n.

All braids in the expansion of one product have the same permutation. Z[B_n] is graded by S_n and h−1 lies in the part of the trivial permutation, so h−1 is a combination of products (3.1) with trivial permutation. After multiplication by β on the right, each of them is the alternating sum of the resolutions of a singular braid whose closure is a knot with v+1 double points. A Vassiliev invariant of order ≤ v vanishes on it, so it takes the same value on cl(hβ) and cl(β). ∎

## 4. Proof of (B)

**Lemma 4.1.** (a) Let w = C_3^kσ_1^{p_1}σ_2^{−q_1}⋯σ_1^{p_s}σ_2^{−q_s} with s, p_i, q_i ≥ 1 have knot closure. Then det(cl(w))+2 > φ^{2s}. (b) Every hyperbolic knot K of braid index 3 satisfies vol(K) < (2v_8/log φ)·log(det(K)+2) < 15.3·log(det(K)+2).

*Proof.* (a) At t = −1, 1+t+t² = 1, so [Bu] gives det(cl(w)) = |det(I−ψ(w))|. Here ψ(σ_1) = R, ψ(σ_2⁻¹) = L, ψ(C_3) = t³I = −I. So ψ(w) = (−1)^kT with T = R^{p_1}L^{q_1}⋯R^{p_s}L^{q_s}, and det(cl(w)) = |2−(−1)^k tr T| ≥ tr T−2, because det(I−X) = 2−tr X in SL(2). Each R^pL^q = (1+pq p; q 1) is entrywise at least RL = (2 1; 1 1), all entries being non-negative, so tr T ≥ tr (RL)^s = φ^{2s}+φ^{−2s} > φ^{2s}.

(b) K is the closure of some w∈B_3. By [FKP2], w is conjugate to a word as in (a), because cl(w) is hyperbolic (the hyperbolic closures are among the generic ones, whatever the exceptions within the generic class), and vol(K) < 4v_8s. By (a), 2s·log φ < log(det(K)+2). So vol(K) < (2v_8/log φ)log(det(K)+2). Finally 2v_8/log φ = 15.227… < 15.3; the external script, item (b), proves this inequality with rational bounds for v_8 and log φ. ∎

Fix Q, v, R, F as in (B) and n ≥ 3. Consider these normal subgroups of B_n:

* NC(σ_1^{2d}) for each q∈Q with q² ≠ −1, d the order of q (q² ≠ 1 by hypothesis);
* γ_{v+1}(P_n);
* NC(σ_1^{2m_V}) for each (𝒟,V)∈R;
* K_Γ for each Γ∈F;
* NC(h_e), if n = 4 and some q∈Q has q² = −1.

None is contained in 𝒵. Non-zero powers of σ_1 map to elements of infinite order in G. If K_Γ ⊂ 𝒵, then 𝒵 would have finite index in B_n and G would be finite. For the other two see Lemmas 3.6 and 3.5.

**Lemma 4.2.** Suppose no q∈Q has q² = −1, or n = 4. Let h be a pure braid of exponent sum 0 in the intersection of the listed subgroups, and let β∈B_n close to a knot. Then cl(hβ) is a knot and I(cl(hβ)) = I(cl(β)).

*Proof.* h is pure, so cl(hβ) is a knot. The slices P(a,q) are preserved by Lemma 3.1 with Lemma 3.2 (q² ≠ −1) or Lemma 3.5 (q² = −1, n = 4); the other invariants by Lemmas 3.6, 3.3, 3.4. ∎

**Proof of (B).** *Unbounded fibres.* (1) Suppose no q∈Q has q² = −1, b ≥ 3, and J is a knot with b(J) ≤ b. Put n = max{3,b(J)} ≤ b and let β∈B_n close to J (stabilise a braid on b(J) strands if b(J) < 3). Theorem A for the listed subgroups and β gives h, c > 0 and k_0 such that K_k = cl(h^kβ), k ≥ k_0, is hyperbolic with volume ≥ ck. By Lemma 4.2 it is a knot with I(K_k) = I(J), and b(K_k) ≤ n ≤ b. So the fibre of J is unbounded; as J was arbitrary, every non-empty fibre is unbounded.

(2) Suppose some q∈Q has q² = −1, b ≥ 4, and J is a knot with b(J) ≤ 4. The same argument with n = 4 and β∈B_4 closing to J shows that the fibre of J is unbounded.

*Bounded fibres.* Let b = 3 and q∈Q with q² = −1, so z = q−q⁻¹ = 2q, z² = −4. At a = 1 the skein relation is that of the Conway polynomial, so P_K(1,q) = ∇_K(z) = Δ_K(−1) and |P_K(1,q)| = det(K). So I(K) determines det(K). Lemma 4.1(b) is the displayed inequality of (B). Knots of braid index ≤ 2 are the unknot and the torus knots T(2,k), which are not hyperbolic. So the hyperbolic members of a fibre have braid index 3 and one common determinant D, and their volumes are below 15.3·log(D+2).

*Equivalences.* (i)⇒(ii) is trivial. (iii)⇒(i): for b ≤ 2 there are no hyperbolic members; for b = 3 with q² = −1 use the previous paragraph. (ii)⇒(iii): if (iii) fails, then since b ≥ 1 is an integer we have b ≥ 3, and either no q∈Q has q² = −1, or some q∈Q has q² = −1 and b ≥ 4. The unknot has braid index 1, so by (1) or (2) its fibre is unbounded and (ii) fails. ∎

## 5. Proof of (C)

### 5.1 Colourings and the value at −1

For an abelian group A let κ(σ_i) be the automorphism of Aⁿ replacing (x_i,x_{i+1}) by (2x_i−x_{i+1},x_i); κ(σ_i)⁻¹ replaces it by (x_{i+1},2x_{i+1}−x_i). For a word w let κ(w) apply its letters in order. κ(σ_1σ_2σ_1) and κ(σ_2σ_1σ_2) both send (a,b,c) to (2a−2b+c,2a−b,a), and distant generators commute, so κ(w) depends only on the braid, and κ(ww′) = κ(w′)κ(w). The braids with κ = id for all abelian groups A form a normal subgroup. Let 𝟏 = (1,…,1) and l(x) = x_1−x_2+x_3−⋯. Each κ(σ_i) fixes multiples of 𝟏 and preserves l.

**Lemma 5.1.** Let γ, γ′∈B_n close to knots K, K′.
(a) The group Fix_A(γ) of fixed points of κ(γ) on Aⁿ is isomorphic to A⊕Hom(H_1(X_2(K)),A).
(b) If κ(γ) = κ(γ′) on (Z/N)ⁿ for all N ≥ 1, then det(K) = det(K′).
(c) If Fix_{Z/N}(γ) consists of constant vectors for all N ≥ 1, then det(K) = 1.
(d) V_K(−1) = ±det(K), and V_K(−1) ≡ 1 mod 4. So det(K) determines V_K(−1).

*Proof.* (a) Colour the strands at the top by x_1,…,x_n. At σ_i the strand from position i is the over-strand; it keeps its colour a and moves to position i+1, and the under-strand changes from b to 2a−b. At σ_i⁻¹ the roles are exchanged. So the bottom colours are κ(γ)x, and colourings of the closure are the fixed points. Use [Co].
(b) Let N = det(K)det(K′). If the order of a finite abelian group B divides N, then |Hom(B,Z/N)| = |B|. So N·det(K) = |Fix(γ)| = |Fix(γ′)| = N·det(K′).
(c) With N = det(K): N = |Fix| = N·det(K).
(d) V_K(−1) is P_K at a = −1, q = i. The skein relation there is −P(L_+)+P(L_−) = 2i·P(L_0), the Conway relation with z = −2i. So V_K(−1) = ∇_K(−2i) = 1−4a_2+16a_4−⋯ ≡ 1 mod 4, and it equals Δ_K(−1). As det(K) is odd, exactly one of ±det(K) is 1 mod 4. ∎

**Lemma 5.2.** κ(Δ_n²)x = 2l(x)𝟏−x for n odd, and κ(Δ_n²)x = x+2l(x)𝟏 for n even. So κ(Δ_n⁴) = id for n odd; κ(Δ_3⁴) = id in B_n for all n ≥ 3; and κ(Δ_n^{2m})x = x+2m·l(x)𝟏 for n even, m∈Z.

*Proof.* Let r_a(y) = 2a−y. For T(y) = ±y+const, r_{T(a)}T = Tr_a. Let d_n = σ_1⋯σ_{n−1}. Then κ(d_n)x = (r_{x_1}x_2,…,r_{x_1}x_n,x_1). Claim: for 0 ≤ k ≤ n, with T_k = r_{x_1}⋯r_{x_k},

κ(d_n^k)x = (T_kx_{k+1},…,T_kx_n,T_kx_1,…,T_kx_k).

For k = 0 this is clear. For the step, the first entry is y_1 = T_kx_{k+1} and r_{y_1}T_k = T_kr_{x_{k+1}} = T_{k+1}; so applying κ(d_n) gives the entries T_{k+1}x_{k+2},…,T_{k+1}x_n,T_{k+1}x_1,…,T_{k+1}x_k and finally y_1 = T_kx_{k+1} = T_kr_{x_{k+1}}x_{k+1} = T_{k+1}x_{k+1}. For k = n, κ(Δ_n²)x = (T_nx_1,…,T_nx_n). As r_ar_b(y) = y+2(a−b), T_n(y) = y+2l(x) for n even and 2l(x)−y for n odd.

For n odd, l(𝟏) = 1, and applying the map twice gives 2l(x)𝟏−(2l(x)𝟏−x) = x, as l is preserved. For n = 3 this applies to the first three coordinates in B_n. For n even, l(𝟏) = 0 and l is preserved, which gives the last formula. ∎

### 5.2 Temperley–Lieb algebras

TL_n is the free Z[δ]-module on planar matchings (diagrams) of n top and n bottom points; DD′ is D on top of D′, each closed loop giving δ. TL_{n−1} ⊂ TL_n by adding a vertical arc on the right. tr_n(D) = δ^{number of loops of the closure of D}; it is a trace.

For 0 ≤ p ≤ n, p ≡ n mod 2, W_{n,p} is the free Z[δ]-module on half-diagrams with p defects: n points, (n−p)/2 disjoint arcs joining pairs of them, and p unjoined points (defects), none under an arc. D acts on a half-diagram u by stacking D on top of u: δ^{loops} times the new half-diagram, or 0 if two defects get joined. Let χ_p^{(n)} be the character of W_{n,p}. Outside the admissible range 0 ≤ p ≤ n with p ≡ n mod 2, set W_{n,p} = 0 and χ_p^{(n)} = 0. Let Δ_{−1} = 0, Δ_0 = 1, Δ_{p+1} = δΔ_p−Δ_{p−1}.

**Lemma 5.3.** tr_n = Σ_pΔ_p(δ)χ_p^{(n)} on TL_n over Z[δ].

*Proof.* Let f_n be the right side, a trace. Clearly f_0 = tr_0, f_1 = tr_1. Let n ≥ 2. By [TL] and the trace property a trace on TL_n is determined by its values on x and on xE_{n−1}, x∈TL_{n−1}. Let ε: TL_{n−1} → TL_{n−2} close the last strand on the right (a loop giving δ). Then E_{n−1}xE_{n−1} = ε(x)E_{n−1}, tr_{n−2}(ε(x)) = tr_{n−1}(x), tr_n(x) = δtr_{n−1}(x) and tr_n(xE_{n−1}) = tr_{n−1}(x).

(i) f_n(x) = δf_{n−1}(x). The half-diagrams in W_{n,p} whose point n is a defect span a TL_{n−1}-submodule U ≅ W_{n−1,p−1} (delete the point n; when p = 0 there are no such half-diagrams and U = 0 = W_{n−1,−1}). In the others n is joined to some i, no defect is under this arc, and cutting it makes i the right-most of p+1 defects; this is a bijection of bases W_{n,p}/U → W_{n−1,p+1} (when p = n there are no such half-diagrams and W_{n,n}/U = 0 = W_{n−1,n+1}). It commutes with diagrams x∈TL_{n−1}: the arc from n continues along the strand of x through i. If x joins i to another defect, then in W_{n,p} the point n becomes a defect, so the result is in U, matching 0; if x joins two other defects, both results are 0. So χ_p^{(n)}(x) = χ_{p−1}^{(n−1)}(x)+χ_{p+1}^{(n−1)}(x), and since χ_{−1}^{(n−1)} = χ_{n+1}^{(n−1)} = 0 and Δ_{−1} = 0, re-indexing gives f_n(x) = Σ_p(Δ_{p+1}+Δ_{p−1})χ_p^{(n−1)}(x) = δf_{n−1}(x).

(ii) f_n(xE_{n−1}) = f_{n−2}(ε(x)). The trace of xE_{n−1} on W_{n,p} is that of E_{n−1}x, whose image is in the span U′ of the half-diagrams with an arc joining n−1 and n. So it is the trace on U′. Removing the arc identifies U′ with W_{n−2,p} (when p = n there are no arcs and U′ = 0 = W_{n−2,n}), and there E_{n−1}x acts as ε(x). So χ_p^{(n)}(xE_{n−1}) = χ_p^{(n−2)}(ε(x)), and summing over p with χ_n^{(n−2)} = 0 gives f_n(xE_{n−1}) = f_{n−2}(ε(x)).

By induction f_n(x) = δtr_{n−1}(x) = tr_n(x) and f_n(xE_{n−1}) = tr_{n−2}(ε(x)) = tr_{n−1}(x) = tr_n(xE_{n−1}). ∎

Now work over Λ = Z[A,A⁻¹] with δ = −A²−A⁻². Let ρ(σ_i) = A+A⁻¹E_i, with inverse A⁻¹+AE_i. This defines a homomorphism ρ: B_n → TL_n^× (Kauffman), and from E_i = A(ρ(σ_i)−A), E_i² = δE_i,

(5.1) (ρ(σ_i)−A)(ρ(σ_i)+A⁻³) = 0.

**Lemma 5.4.** ρ(Δ_n²) acts on W_{n,p} as a unit c_{n,p} = ±A^j of Λ.

*Proof.* ρ(Δ²) commutes with all ρ(σ_i), hence with all E_i and with TL_n. Work over Q(A), where δ ≠ 0. Let j = (n−p)/2, let u_0 have defects 1,…,p and arcs {p+1,p+2},…,{n−1,n}, and E = E_{p+1}E_{p+3}⋯E_{n−1}. Then Eu_0 = δ^ju_0, and E maps each half-diagram to a multiple of u_0 (a non-zero result contains the j arcs of u_0 and has p defects). So ρ(Δ²)u_0 = δ^{−j}Eρ(Δ²)u_0 = cu_0. For a half-diagram u let D be the diagram with top half u, bottom half u_0, and defects joined in order; Du_0 = δ^ju, so ρ(Δ²)u = δ^{−j}Dρ(Δ²)u_0 = cu. The matrix of ρ(Δ²) on half-diagrams has entries in Λ, so c∈Λ; the same holds for Δ^{−2} and c⁻¹. The units of Λ are ±A^j. ∎

(the external script finds c_{n,p} = A^{p²+2p−3n} for n ≤ 5; only the form ±A^j is used.)

**Lemma 5.5.** For β∈B_n with knot closure K, in Λ: δ·V_K(A^{−4}) = (−A³)^{−e(β)}tr_n(ρ(β)).

*Proof.* Work over Q(A), t^{1/2} = A^{−2}. For β∈B_n put f_n(β) = V_{cl(β)} and f′_n(β) = δ⁻¹(−A³)^{−e(β)}tr_n(ρ(β)). Both families satisfy: (1) invariance under conjugation; (2) f_{n+1}(βσ_n^{±1}) = f_n(β); (3) t⁻¹f(ασ_iτ)−tf(ασ_i⁻¹τ) = (t^{1/2}−t^{−1/2})f(ατ); (4) f_1(1) = 1. For f this is the definition of V. For f′: (2) follows from tr_{n+1}(x(A^{±1}+A^{∓1}E_n)) = (A^{±1}δ+A^{∓1})tr_n(x) = −A^{±3}tr_n(x), and (3) from

A⁴(−A⁻³)(A+A⁻¹E_i)−A⁻⁴(−A³)(A⁻¹+AE_i) = −A²+A⁻² = t^{1/2}−t^{−1/2}.

These properties determine the family, by induction on n. By (3), t^{−e}f_n factors through the Hecke algebra over Q(A) with q = t^{1/2}, which is spanned by the images of B_{n−1} and of elements xσ_{n−1}y with x,y∈B_{n−1}. On xσ_{n−1}y, (1) and (2) give f_{n−1}(yx). On x∈B_{n−1}, (3) with α = x, i = n−1 and (2) give (t⁻¹−t)f_{n−1}(x) = (t^{1/2}−t^{−1/2})f_n(x). So f = f′. ∎

### 5.3 The construction

Let S, J and the integer n ≥ max{3,b(J)} be as in (C). Let L be the least common multiple of the orders of the elements of S (L = 1 if S = ∅), M = 4L. Since n is an integer with n ≥ b(J), choose β∈B_n closing to J (stabilising if necessary). If n = 4, −1∈S and J is the unknot, take β = σ_1⁻¹σ_2σ_3, which closes to the unknot by Markov destabilisation.

*Subgroups.* N_1 = NC(σ_1^M) is not contained in 𝒵. If −1∈S, then n ≥ 4 by hypothesis, and N_2 = NC(Δ_3⁴) is not contained in 𝒵, since Δ_3² maps to a Dehn twist about a curve (3 of the n+1 ≥ 5 punctures inside). Theorem A for β and N_1 (and N_2 if −1∈S) gives h, c > 0 and k_0 ≥ 1. Fix words for h and β with a_− and b_− negative letters; a_− ≥ 1, since e(h) = 0 and h ≠ 1.

*Knots.* For k ≥ k_0 let w_k = h^kβ, a word with ka_−+b_− negative letters, let m_k be the least integer with Mm_k > ka_−+b_−, and K_k = cl(w_kΔ^{2Mm_k}). It is a knot, and by Theorem A it is hyperbolic with vol(K_k) ≥ ck; the uniformity in m is used here.

*Positivity.* For each i, Δ = X_iσ_i with X_i a positive word (Garside), so Δ²σ_i⁻¹ = ΔX_i is positive. Δ² is central, so each of the ka_−+b_− negative letters of w_k can absorb one factor Δ², and at least one factor Δ² is left. So w_kΔ^{2Mm_k} = Δ²w′ with w′ positive. By [Pos] K_k has braid index exactly n, and u(K_k) = g(K_k) = (e(β)+n(n−1)Mm_k−n+1)/2.

*Genus and volume.* Mm_k > k gives g(K_k) → ∞. Also Mm_k ≤ ka_−+b_−+M, so g(K_k) ≤ C′k for k ≥ 1 with C′ = ½(|e(β)|+n(n−1)(a_−+b_−+M)). So vol(K_k) ≥ (c/C′)g(K_k). The knots required in (C) are K_{k_0+j}, j ≥ 0, with the constant c/C′.

*Values at z∈S, z ≠ −1.* Choose A∈C with A^{−4} = z. Then A⁴ ≠ −1, so δ(A) = −A^{−2}(A⁴+1) ≠ 0, and A^M = A^{4L} = 1. By (5.1), ρ(σ_i) specialised at A is annihilated by (X−A)(X+A⁻³), whose roots are distinct, as A⁴ ≠ −1, and are M-th roots of unity, as M is even. So ρ(σ_i)^M = 1 and ρ(h) = 1. The identities of Lemmas 5.3 and 5.4 hold over Λ and can be specialised at A. As c_{n,p}(A)^M = (±A^j)^M = 1, for all x∈B_n and all integers r

tr_n(ρ(xΔ^{2Mr})) = Σ_pΔ_pc_{n,p}(A)^{Mr}χ_p(ρ(x)) = tr_n(ρ(x)).

Also (−A³)^{n(n−1)Mm_k} = 1. By Lemma 5.5, with e(h) = 0,

δ(A)V_{K_k}(z) = (−A³)^{−e(β)}tr_n(ρ(h)^kρ(β)) = δ(A)V_J(z).

*Value at −1, if −1∈S.* By Lemma 5.2 κ(Δ_3⁴) = id, so κ(h) = id for every abelian group.

If n ≥ 5 is odd, κ(Δ_n^{2Mm_k}) = id as Mm_k is even. So κ(w_kΔ^{2Mm_k}) = κ(β), det(K_k) = det(J) by Lemma 5.1(b), and V_{K_k}(−1) = V_J(−1) by Lemma 5.1(d).

If n = 4 and β = σ_1⁻¹σ_2σ_3, then κ(β)(a,b,c,d) = (b,4b−2a−c,4b−2a−d,2b−a). Let x = (a,b,c,d) be fixed by κ(w_kΔ^{2Mm_k}) = κ(Δ_4^{2Mm_k})κ(β). As l is preserved, Lemma 5.2 gives κ(β)x+s𝟏 = x with s = 2Mm_k·l(x):

a = b+s, b = 4b−2a−c+s, c = 4b−2a−d+s, d = 2b−a+s.

The first and last give d = b. The second gives c = 3b−2a+s = b−s. So l(x) = (b+s)−b+(b−s)−b = 0, hence s = 0 and a = b = c = d. No division was made, so this holds over every Z/N. By Lemma 5.1(c),(d), det(K_k) = 1 and V_{K_k}(−1) = 1 = V_J(−1).

(If n = 4 and −1∉S, this step is not needed and J is arbitrary.) This proves (C). ∎

The special braid matters: the external script, item (c), finds det(cl(σ_1σ_2σ_3Δ_4^{2m})) = |4m+1| for |m| ≤ 6, whereas for σ_1⁻¹σ_2σ_3 it is 1.

## 6. Proof of (D)

*b ≤ 3.* Knots of braid index ≤ 2 are not hyperbolic. Δ_K determines det(K) = |Δ_K(−1)|, so by Lemma 4.1(b) the hyperbolic members of a fibre have volume below 15.3·log(D+2), D their common determinant.

*The Burau kernel.* Let n ≥ 3 and B(n) = ker Ψ = ker ψ. As ψ(Δ^{2j}) = t^{nj}I, B(n)∩𝒵 = 1; so B(n) is contained in 𝒵 only if it is trivial. Let h∈B(n) be pure and β∈B_n close to a knot. Then Ψ(hβ) = Ψ(β), so by [Bu] the knots cl(hβ) and cl(β) have the same Alexander polynomial up to units ±t^j, and so the same polynomial normalised by Δ(t) = Δ(t⁻¹), Δ(1) = 1.

(6.1) *If B(n) ≠ 1 and J is a knot with b(J) ≤ n, then the fibre of Δ_J on knots of braid index ≤ n is unbounded.* Let β∈B_n close to J. Theorem A for the single subgroup B(n) gives a pure h∈B(n) with cl(h^kβ) hyperbolic of volume ≥ ck for k ≥ k_0. These are knots of braid index ≤ n with Alexander polynomial Δ_J.

*b ≥ 5.* B(5) ≠ 1 (Bigelow). Explicitly, let ψ_1 = σ_3⁻¹σ_2σ_1²σ_2σ_4³σ_3σ_2, ψ_2 = σ_4⁻¹σ_3σ_2σ_1⁻²σ_2σ_1²σ_2²σ_1σ_4⁵ and

ω = [ψ_1⁻¹σ_4ψ_1, ψ_2⁻¹σ_4σ_3σ_2σ_1²σ_2σ_3σ_4ψ_2], a 122-letter conjugate of Bigelow's word. Writing u and v for the two factors in the bracket, Bigelow uses B = u⁻¹v⁻¹uv and our convention gives ω = uvu⁻¹v⁻¹ = (uv)B(uv)⁻¹. Bigelow's paper gives the length as 120, though the letters as printed number 122.

The external script, item (e), computes Ψ(ω) = I exactly, and finds that the image of ω in H_5(q), q of order 5, is not 1, so ω ≠ 1. For n > 5, Ψ of a braid on the first five strands is the block sum of its matrix in B_5 and an identity matrix, and B_5 → B_n is injective, so B(n) ≠ 1. Given a knot J with b(J) ≤ b, apply (6.1) with n = max{5,b(J)} ≤ b. So every non-empty fibre is unbounded.

*b = 4.* If the Burau representation of B_4 is not faithful, then B(4) ≠ 1, and by (6.1) with n = 4 every non-empty fibre is unbounded. So if one non-empty fibre is bounded, the representation is faithful. ∎

## 7. What the computations establish

The external script embeds all its data and uses exact arithmetic (integers, rationals, cyclotomic integers, and Laurent polynomials) for every check relied on by the proof and for all algebraic and determinant checks. The proof relies on it in three places: h_e = 1 in H_4(±i) and Ψ(h_e) ≠ I (Lemma 3.5); 2v_8/log φ < 15.3 (Lemma 4.1, proved by rational bounds for v_8 and log φ); and Ψ(ω) = I, ω ≠ 1 (Section 6, where Bigelow's theorem would also suffice). The other items test general statements proved above on small cases: on 528 closed 3-braid knots, exact checks of the determinant identities and det+2 > φ^{2s} together with an auxiliary floating-point comparison (using math.log and an approximate value of v_8) of 4v_8s/log(det+2) against 15.3 and its planted rejection at 15.0; the full-twist formula for n ≤ 7; the trace formula for n ≤ 6; the twist scalars for n ≤ 5; the bracket formula on chiral knots (using an exact integer parity sign for (−1)^e); and sample witnesses for (C). Hyperbolic volumes are not computed.
