module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Bienstock, Matias Villagra,
   "Advanced Cutting-Plane Algorithms for ACOPF", arXiv:2510.21698 (v1),
   https://arxiv.org/abs/2510.21698v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_21698.AcopfFormulations
public import Papers.arxiv_2510_21698.ContractionJabr
public import Papers.arxiv_2510_21698.SdpCuts
public import Papers.arxiv_2510_21698.SdpCutsSpecial

/-!
# SDP Optimal-Value Dominance and Clique Cutting-Plane Relaxations for ACOPF

Optimal-value dominance $z_C \le z_R$, Jabr and permuted Jabr validity on `SDP-R`, sparse clique
principal submatrices $X_C(y)$, dynamic cutting-plane outer approximations $M$, automatic
$3$-cycle $\sqrt{2}\,\varepsilon$ Frobenius robustness, and intended-domain non-vacuity from
Section III and Section IV-B of Bienstock
and Villagra (`arXiv:2510.21698v1`), formalized under standard Lean axioms:

1. **Jabr validity and dominance $z_C \le z_R$**: `jabr_of_isSdpComplexFeasible`,
   `jabr_of_isSdpRealFeasible`, `permuted_jabr_of_isSdpRealFeasible`,
   `isSdpComplexFeasible_transpose_assocHerm`, `sdpComplexOptVal_le_sdpRealOptVal`,
   `sdpComplexValue_le_sdpRealValue`, `exists_sdpRealFeasible_not_sdpComplexFeasible_assocHerm`.
2. **Clique PSD cutting-plane outer approximations**: `NetworkClique.hermMatrix`,
   `CliquePsdCut.eval`, `CliquePsdCut.ofEigenCut`, `CliquePsdCut.ofProjCut`,
   `IsCutRelaxationFeasible`, `cutRelaxationOptVal`,
   `isCutRelaxationFeasible_of_isSdpComplexFeasible`,
   `isCutRelaxationFeasible_union_of_isSdpComplexFeasible`, `cutRelaxationOptVal_mono`,
   `not_isCutRelaxationFeasible_insert_eigen_and_proj`,
   `threeCycle_infDist_hermPsdCone_le_sqrt_two_mul_of_isLinearFlowFeasible`,
   `threeCycle_infDist_hermPsdCone_le_sqrt_two_mul`, and `relaxation_hierarchy_optVal`.
3. **Intended-domain joint non-vacuity**: `threeBusTriangleNet`, `threeBusTriangleClique`,
   `threeBusPhasor`, `threeBusFlowVars`, `threeBusViolatedFlowVars`,
   `isAcopfComplexFeasible_threeBusTriangleNet`,
   `isM0Feasible_and_not_posSemidef_threeBusViolatedFlowVars`, and `threeBusTriangleNet_nonvacuity`.
-/

@[expose] public section

namespace Papers.arxiv_2510_21698

open scoped ComplexConjugate ComplexOrder Matrix

private lemma isHermitian_apply_swap {B : Type*} {X : Matrix B B ℂ} (hX : X.IsHermitian)
    (k m : B) : X m k = conj (X k m) := by
  simpa only [Matrix.conjTranspose_apply, RCLike.star_def] using congrFun (congrFun hX.symm m) k

/-! ### Jabr validity on `SDP-R`, contraction from `SDP-R` to `SDP-C`,
  and dominance $z_C \le z_R$ -/

namespace AcopfNetwork

section SdpDominance
variable {B E G : Type*}

/-- Every `SDP-C` feasible flow vector satisfies the Jabr second-order cone inequality
$c_{km}^2 + s_{km}^2 \le v_k^{(2)} v_m^{(2)}$ on every branch `e : E`. -/
theorem jabr_of_isSdpComplexFeasible [Fintype E] [Fintype G] {net : AcopfNetwork B E G}
    {y : AcopfFlowVars B E G} {X : Matrix B B ℂ} (h : net.IsSdpComplexFeasible y X) (e : E) :
    y.c e ^ 2 + y.s e ^ 2 ≤ y.vSq (net.src e) * y.vSq (net.dst e) := by
  obtain ⟨_, hv, hc, hs, hX⟩ := AcopfNetwork.isSdpComplexFeasible_iff_re_im.mp h
  rw [hc e, hs e, hv (net.src e), hv (net.dst e)]
  have hdet : 0 ≤ ((X.submatrix ![net.src e, net.dst e] ![net.src e, net.dst e]).det).re :=
    (Complex.nonneg_iff.mp (hX.submatrix ![net.src e, net.dst e]).det_nonneg).1
  have hswap : X (net.dst e) (net.src e) = conj (X (net.src e) (net.dst e)) :=
    isHermitian_apply_swap hX.isHermitian (net.src e) (net.dst e)
  have h0_im : (X (net.src e) (net.src e)).im = 0 := by
    simpa using congrArg Complex.im (hX.isHermitian.coe_re_apply_self (net.src e)).symm
  have h1_im : (X (net.dst e) (net.dst e)).im = 0 := by
    simpa using congrArg Complex.im (hX.isHermitian.coe_re_apply_self (net.dst e)).symm
  rw [Matrix.det_fin_two] at hdet
  simp only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, hswap, Complex.sub_re, Complex.mul_re, Complex.conj_re,
    Complex.conj_im, h0_im, h1_im] at hdet
  linarith

/-- Every `SDP-R` feasible flow vector satisfies the Jabr second-order cone inequality
$c_{km}^2 + s_{km}^2 \le v_k^{(2)} v_m^{(2)}$ on every branch `e : E`. -/
theorem jabr_of_isSdpRealFeasible [Fintype E] [Fintype G] {net : AcopfNetwork B E G}
    {y : AcopfFlowVars B E G} {W : Matrix (B ⊕ B) (B ⊕ B) ℝ}
    (h : net.IsSdpRealFeasible y W) (e : E) :
    y.c e ^ 2 + y.s e ^ 2 ≤ y.vSq (net.src e) * y.vSq (net.dst e) := by
  obtain ⟨_, hv, hc, hs, hW⟩ := AcopfNetwork.isSdpRealFeasible_iff.mp h
  rw [hc e, hs e, hv (net.src e), hv (net.dst e)]
  exact jabr_realPsd hW (net.src e) (net.dst e)

/-- Every `SDP-R` feasible matrix `W` satisfies all $S_4$-permuted Jabr inequalities along the
$4 \times 4$ branch principal submatrix `principalSubmatrix4 W (net.src e) (net.dst e)`. -/
theorem permuted_jabr_of_isSdpRealFeasible [Fintype E] [Fintype G] {net : AcopfNetwork B E G}
    {y : AcopfFlowVars B E G} {W : Matrix (B ⊕ B) (B ⊕ B) ℝ}
    (h : net.IsSdpRealFeasible y W) (e : E) (σ : Equiv.Perm (Fin 4)) :
    let S := (principalSubmatrix4 W (net.src e) (net.dst e)).submatrix σ σ
    (S 0 1 + S 2 3) ^ 2 + (S 0 3 - S 1 2) ^ 2 ≤ (S 0 0 + S 2 2) * (S 1 1 + S 3 3) :=
  permuted_jabr_submatrix4 (AcopfNetwork.isSdpRealFeasible_iff.mp h).2.2.2.2
    (net.src e) (net.dst e) σ

/-- Key contraction feasibility theorem: if `(y, W)` is feasible for `SDP-R`, then
`(y, (assocHerm W)ᵀ)` is feasible for `SDP-C` with identical operational variables `y` and
identical objective value. -/
theorem isSdpComplexFeasible_transpose_assocHerm [Fintype E] [Fintype G]
    {net : AcopfNetwork B E G} {y : AcopfFlowVars B E G} {W : Matrix (B ⊕ B) (B ⊕ B) ℝ}
    (h : net.IsSdpRealFeasible y W) : net.IsSdpComplexFeasible y (assocHerm W)ᵀ := by
  obtain ⟨hM0, hv, hc, hs, hW⟩ := AcopfNetwork.isSdpRealFeasible_iff.mp h
  have hSymm : W.IsSymm := Matrix.isHermitian_iff_isSymm.mp hW.isHermitian
  exact AcopfNetwork.isSdpComplexFeasible_iff_re_im.mpr
    ⟨hM0, fun k ↦ by rw [transpose_assocHerm_re, hv k],
     fun e ↦ by rw [transpose_assocHerm_re_of_isSymm hSymm, hc e],
     fun e ↦ by rw [transpose_assocHerm_im, hs e], posSemidef_transpose_assocHerm hW⟩

/-- Unconditional optimal-value dominance $z_C \le z_R$: the optimal value of `SDP-C` is at most
the optimal value of `SDP-R` on every ACOPF network. -/
theorem sdpComplexOptVal_le_sdpRealOptVal [Fintype E] [Fintype G] (net : AcopfNetwork B E G) :
    net.sdpComplexOptVal ≤ net.sdpRealOptVal := by
  rw [AcopfNetwork.sdpComplexOptVal_def, AcopfNetwork.sdpRealOptVal_def,
    ← AcopfNetwork.optValOfSet_def, ← AcopfNetwork.optValOfSet_def]
  exact AcopfNetwork.optValOfSet_anti fun _ ⟨W, hW⟩ ↦
    ⟨(assocHerm W)ᵀ, isSdpComplexFeasible_transpose_assocHerm hW⟩

/-- Real-valued optimal-value dominance $z_C \le z_R$ under `SDP-R` feasibility and `BddBelow` on
`SDP-C` objective values. -/
theorem sdpComplexValue_le_sdpRealValue [Fintype E] [Fintype G] (net : AcopfNetwork B E G)
    (hFeas : ∃ y W, net.IsSdpRealFeasible y W)
    (hBdd : BddBelow (net.objective '' {y | ∃ X, net.IsSdpComplexFeasible y X})) :
    net.sdpComplexValue ≤ net.sdpRealValue := by
  obtain ⟨y₀, W₀, hyW₀⟩ := hFeas
  rw [AcopfNetwork.sdpComplexValue_def, AcopfNetwork.sdpRealValue_def]
  exact csInf_le_csInf hBdd ⟨net.objective y₀, y₀, ⟨W₀, hyW₀⟩, rfl⟩ <|
    Set.image_mono fun _ ⟨W, hW⟩ ↦
      ⟨(assocHerm W)ᵀ, isSdpComplexFeasible_transpose_assocHerm hW⟩

end SdpDominance
end AcopfNetwork

/-! ### 2-Bus AC network witness for the contraction transpose sign convention -/

private noncomputable def twoBusPhaseShiftNet : AcopfNetwork (Fin 2) Unit Unit where
  src _ := 0; dst _ := 1; genBus _ := 0
  src_ne_dst _ := by decide
  pLoad := ![0, 2 / 5]; qLoad := ![0, -(4 / 5)]; vMin _ := 9 / 10; vMax _ := 11 / 10
  gkk _ := 1; bkk _ := -1; gkm _ := -1; bkm _ := 1
  gmk _ := -1; bmk _ := 1; gmm _ := 1; bmm _ := -1
  uCap _ := ENNReal.ofReal 1
  pGenMin _ := 0; pGenMax _ := 2; qGenMin _ := -1; qGenMax _ := 1; cost _ p := p ^ 2

private noncomputable def twoBusPhaseShiftVars : AcopfFlowVars (Fin 2) Unit Unit where
  pGen _ := 4 / 5; qGen _ := -(2 / 5); c _ := 4 / 5; s _ := 3 / 5; vSq _ := 1
  pFrom _ := 4 / 5; pTo _ := -(2 / 5); qFrom _ := -(2 / 5); qTo _ := 4 / 5

/-- Concrete 2-bus AC network witness with non-zero branch susceptance (`net.bkm () ≠ 0`) and a
rank-one AC-exact `SDP-R` feasible solution `(y, W)` having non-zero phase shift (`y.s () ≠ 0`)
such that `(y, assocHerm W)` violates the sine linking equation of `SDP-C`, whereas
`(y, (assocHerm W)ᵀ)` satisfies every `SDP-C` constraint. -/
theorem exists_sdpRealFeasible_not_sdpComplexFeasible_assocHerm :
    ∃ (net : AcopfNetwork (Fin 2) Unit Unit) (y : AcopfFlowVars (Fin 2) Unit Unit)
      (W : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ),
      net.bkm () ≠ 0 ∧ y.s () ≠ 0 ∧ net.IsSdpRealFeasible y W ∧
      net.IsSdpComplexFeasible y (assocHerm W)ᵀ ∧ ¬ net.IsSdpComplexFeasible y (assocHerm W) := by
  let eC : Fin 2 → ℝ := ![1, 4 / 5]
  let fC : Fin 2 → ℝ := ![0, -(3 / 5)]
  let W : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
    Matrix.vecMulVec (Sum.elim eC fC) (Sum.elim eC fC)
  have hAcR : twoBusPhaseShiftNet.IsAcopfRealFeasible twoBusPhaseShiftVars eC fC := by
    refine AcopfNetwork.isAcopfRealFeasible_iff.mpr
      ⟨AcopfNetwork.isM0Feasible_iff.mpr
        ⟨AcopfNetwork.isLinearFlowFeasible_iff.mpr
          ⟨fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_, ?_⟩, fun ⟨⟩ ↦ ?_⟩,
       fun k ↦ ?_, ?_⟩
    · fin_cases k <;> norm_num [twoBusPhaseShiftNet, twoBusPhaseShiftVars]
    · fin_cases k <;> simp only [AcopfNetwork.busBranchFlow_eq_sum, AcopfNetwork.busGenSum_eq_sum,
        Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton] <;>
        norm_num [twoBusPhaseShiftNet, twoBusPhaseShiftVars]
    · fin_cases k <;> simp only [AcopfNetwork.busBranchFlow_eq_sum, AcopfNetwork.busGenSum_eq_sum,
        Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton] <;>
        norm_num [twoBusPhaseShiftNet, twoBusPhaseShiftVars]
    · refine ⟨fun ⟨⟩ ↦ ?_, fun ⟨⟩ ↦ ?_, fun ⟨⟩ ↦ ?_, fun ⟨⟩ ↦ ?_, fun ⟨⟩ ↦ ?_⟩ <;>
        norm_num [twoBusPhaseShiftNet, twoBusPhaseShiftVars]
    · rw [show twoBusPhaseShiftNet.uCap () = ENNReal.ofReal 1 from rfl,
        ← ENNReal.ofReal_pow zero_le_one]
      exact ENNReal.ofReal_le_ofReal (by norm_num [twoBusPhaseShiftVars])
    · fin_cases k <;> norm_num [twoBusPhaseShiftVars, eC, fC]
    · refine ⟨fun ⟨⟩ ↦ ?_, fun ⟨⟩ ↦ ?_⟩ <;>
        norm_num [twoBusPhaseShiftNet, twoBusPhaseShiftVars, eC, fC]
  have hSdpR := AcopfNetwork.isSdpRealFeasible_vecMulVec hAcR
  refine ⟨twoBusPhaseShiftNet, twoBusPhaseShiftVars, W, by norm_num [twoBusPhaseShiftNet],
    by norm_num [twoBusPhaseShiftVars], hSdpR,
    AcopfNetwork.isSdpComplexFeasible_transpose_assocHerm hSdpR, fun hBad ↦ ?_⟩
  have hs := (AcopfNetwork.isSdpComplexFeasible_iff_re_im.mp hBad).2.2.2.1 ()
  rw [assocHerm_im] at hs
  norm_num [twoBusPhaseShiftNet, twoBusPhaseShiftVars, W, eC, fC, Matrix.vecMulVec_apply] at hs

/-! ### Network cliques, principal Hermitian submatrices, and dynamic cutting-plane relaxations -/

namespace NetworkClique
variable {B E G C : Type*}

/-- Complex clique matrix $X_C(y) \in \mathbb{C}^{C \times C}$ assembled from the squared-voltage
and branch cosine/sine variables of `y : AcopfFlowVars B E G` along `clq : NetworkClique net C`. -/
noncomputable def rawMatrix {net : AcopfNetwork B E G} (clq : NetworkClique net C)
    (y : AcopfFlowVars B E G) : Matrix C C ℂ :=
  let _ := Classical.decEq C
  let _ := Classical.decEq B
  Matrix.of fun i j : C ↦
    if h : i = j then ((y.vSq (clq.bus i) : ℝ) : ℂ)
    else
      let e := clq.edge i j h
      if net.src e = clq.bus i then ⟨y.c e, y.s e⟩ else ⟨y.c e, -y.s e⟩

lemma rawMatrix_diag {net : AcopfNetwork B E G} (clq : NetworkClique net C)
    (y : AcopfFlowVars B E G) (i : C) :
    clq.rawMatrix y i i = ((y.vSq (clq.bus i) : ℝ) : ℂ) := by simp [rawMatrix]

/-- `clq.rawMatrix y` is Hermitian for every `y : AcopfFlowVars B E G`. -/
theorem isHermitian_rawMatrix {net : AcopfNetwork B E G} (clq : NetworkClique net C)
    (y : AcopfFlowVars B E G) : (clq.rawMatrix y).IsHermitian := by
  classical
  ext i j
  simp only [Matrix.conjTranspose_apply, RCLike.star_def]
  by_cases hij : i = j
  · subst hij; rw [rawMatrix_diag, Complex.conj_ofReal]
  · have hji : j ≠ i := Ne.symm hij
    have hedge : clq.edge j i hji = clq.edge i j hij := clq.edge_symm j i hji
    have hbus_ne : clq.bus i ≠ clq.bus j := clq.bus.injective.ne hij
    simp only [rawMatrix, Matrix.of_apply, hij, hji, ↓reduceDIte, hedge]
    rcases clq.edge_endpoints i j hij with ⟨hsrc, _⟩ | ⟨hsrc, _⟩
    · simp only [hsrc, hbus_ne, ↓reduceIte]; apply Complex.ext <;> simp
    · simp only [hsrc, hbus_ne.symm, ↓reduceIte]; apply Complex.ext <;> simp

/-- Bundled Hermitian principal matrix $X_C(y) \in \mathbb{H}^C$ (`Matrix.HermFrobenius C`)
associated to flow variables `y` on `clq : NetworkClique net C`. -/
noncomputable def hermMatrix {net : AcopfNetwork B E G} (clq : NetworkClique net C)
    (y : AcopfFlowVars B E G) : Matrix.HermFrobenius C :=
  Matrix.HermFrobenius.ofIsHermitian (clq.rawMatrix y) (clq.isHermitian_rawMatrix y)

@[simp, grind =]
lemma toMatrix_hermMatrix {net : AcopfNetwork B E G} (clq : NetworkClique net C)
    (y : AcopfFlowVars B E G) : (clq.hermMatrix y).toMatrix = clq.rawMatrix y := rfl

@[grind =]
lemma re_hermMatrix_diag {net : AcopfNetwork B E G} (clq : NetworkClique net C)
    (y : AcopfFlowVars B E G) (i : C) :
    ((clq.hermMatrix y).toMatrix i i).re = y.vSq (clq.bus i) := by
  rw [toMatrix_hermMatrix, rawMatrix_diag, Complex.ofReal_re]

/-- For any `SDP-C` feasible pair `(y, X)`, `(clq.hermMatrix y).toMatrix` coincides with the
principal submatrix `X.submatrix clq.bus clq.bus`. -/
theorem toMatrix_hermMatrix_eq_submatrix {net : AcopfNetwork B E G} [Fintype E] [Fintype G]
    (clq : NetworkClique net C) {y : AcopfFlowVars B E G} {X : Matrix B B ℂ}
    (h : net.IsSdpComplexFeasible y X) :
    (clq.hermMatrix y).toMatrix = X.submatrix clq.bus clq.bus := by
  classical
  obtain ⟨_, hv, hc, hs, hX⟩ := AcopfNetwork.isSdpComplexFeasible_iff_re_im.mp h
  ext i j; simp only [toMatrix_hermMatrix, Matrix.submatrix_apply]
  by_cases hij : i = j
  · subst hij; rw [rawMatrix_diag, hv (clq.bus i)]
    exact hX.isHermitian.coe_re_apply_self (clq.bus i)
  · have hbus_ne : clq.bus i ≠ clq.bus j := clq.bus.injective.ne hij
    simp only [rawMatrix, Matrix.of_apply, hij, ↓reduceDIte]
    rcases clq.edge_endpoints i j hij with ⟨hsrc, hdst⟩ | ⟨hsrc, hdst⟩
    · simp only [hsrc, ↓reduceIte]; rw [← hsrc, ← hdst]; exact Complex.ext (hc _) (hs _)
    · simp only [hsrc, hbus_ne.symm, ↓reduceIte]
      rw [← hsrc, ← hdst, isHermitian_apply_swap hX.isHermitian (net.src (clq.edge i j hij))
        (net.dst (clq.edge i j hij))]
      exact Complex.ext (by simp [hc _]) (by simp [hs _])

/-- For any `SDP-C` feasible pair `(y, X)`, the clique matrix `clq.hermMatrix y` belongs to
`ProperCone.hermPsdCone C`. -/
theorem hermMatrix_mem_hermPsdCone_of_isSdpComplexFeasible [Fintype C] [Fintype E] [Fintype G]
    {net : AcopfNetwork B E G} (clq : NetworkClique net C)
    {y : AcopfFlowVars B E G} {X : Matrix B B ℂ} (h : net.IsSdpComplexFeasible y X) :
    clq.hermMatrix y ∈ ProperCone.hermPsdCone C := by
  rw [ProperCone.mem_hermPsdCone_iff, clq.toMatrix_hermMatrix_eq_submatrix h]
  exact (AcopfNetwork.isSdpComplexFeasible_iff.mp h).2.2.2.2.submatrix clq.bus

end NetworkClique

namespace CliquePsdCut
variable {B E G : Type*}

/-- Real coordinate linear functional evaluating `cut : CliquePsdCut net` on `y` via
`sdpCutLinearForm`. -/
noncomputable def eval {net : AcopfNetwork B E G} (cut : CliquePsdCut net)
    (y : AcopfFlowVars B E G) : ℝ :=
  sdpCutLinearForm cut.normal (fun i ↦ y.vSq (cut.clique.bus i))
    (fun i j ↦ ((cut.clique.hermMatrix y).toMatrix i j).re)
    (fun i j ↦ ((cut.clique.hermMatrix y).toMatrix i j).im)

lemma eval_def {net : AcopfNetwork B E G} (cut : CliquePsdCut net) (y : AcopfFlowVars B E G) :
    cut.eval y = sdpCutLinearForm cut.normal (fun i ↦ y.vSq (cut.clique.bus i))
      (fun i j ↦ ((cut.clique.hermMatrix y).toMatrix i j).re)
      (fun i j ↦ ((cut.clique.hermMatrix y).toMatrix i j).im) := rfl

/-- `cut.eval y` equals the Frobenius inner product
`inner ℝ cut.normal (cut.clique.hermMatrix y)`. -/
theorem eval_eq_inner {net : AcopfNetwork B E G} (cut : CliquePsdCut net)
    (y : AcopfFlowVars B E G) : cut.eval y = inner ℝ cut.normal (cut.clique.hermMatrix y) := by
  rw [inner_eq_sdpCutLinearForm, eval_def]
  congr 1; ext i; exact (cut.clique.re_hermMatrix_diag y i).symm

/-- Soundness of every `CliquePsdCut`: `0 ≤ cut.eval y` for every `SDP-C` feasible `(y, X)`. -/
theorem eval_nonneg_of_isSdpComplexFeasible [Fintype E] [Fintype G] {net : AcopfNetwork B E G}
    (cut : CliquePsdCut net) {y : AcopfFlowVars B E G} {X : Matrix B B ℂ}
    (h : net.IsSdpComplexFeasible y X) : 0 ≤ cut.eval y := by
  rw [eval_eq_inner]
  exact ProperCone.inner_nonneg_of_mem_hermPsdCone cut.normal_mem
    (cut.clique.hermMatrix_mem_hermPsdCone_of_isSdpComplexFeasible h)

/-- Minimum-eigenvector clique PSD cut generated at iterate `y₀` on `clq`. -/
noncomputable def ofEigenCut {net : AcopfNetwork B E G} {m : ℕ} [NeZero m]
    (clq : NetworkClique net (Fin m)) (y₀ : AcopfFlowVars B E G) : CliquePsdCut net where
  size := m; clique := clq
  normal := eigenCutMatrix (minEigenvector (clq.hermMatrix y₀))
  normal_mem := eigenCutMatrix_mem_hermPsdCone _

/-- Strict separation by `CliquePsdCut.ofEigenCut`: if `clq.hermMatrix y₀` is not positive
semidefinite, then `(ofEigenCut clq y₀).eval y₀ = minEigenvalue (clq.hermMatrix y₀) < 0`. -/
theorem eval_ofEigenCut_self_lt_zero {net : AcopfNetwork B E G} {m : ℕ} [NeZero m]
    (clq : NetworkClique net (Fin m)) {y₀ : AcopfFlowVars B E G}
    (hnot : ¬ (clq.hermMatrix y₀).toMatrix.PosSemidef) : (ofEigenCut clq y₀).eval y₀ < 0 := by
  rw [eval_eq_inner]
  change inner ℝ (eigenCutMatrix (minEigenvector (clq.hermMatrix y₀))) (clq.hermMatrix y₀) < 0
  rw [eigenCut_eval_minEigenvector]; exact minEigenvalue_lt_zero_of_not_posSemidef hnot

/-- Frobenius-projection (maximum-distance) clique PSD cut generated at iterate `y₀` on `clq`. -/
noncomputable def ofProjCut {net : AcopfNetwork B E G} {m : ℕ}
    (clq : NetworkClique net (Fin m)) (y₀ : AcopfFlowVars B E G) : CliquePsdCut net where
  size := m; clique := clq
  normal := projCutMatrix (clq.hermMatrix y₀); normal_mem := projCutMatrix_mem_hermPsdCone _

/-- Strict separation by `CliquePsdCut.ofProjCut`: if `clq.hermMatrix y₀` is not positive
semidefinite, then `(ofProjCut clq y₀).eval y₀ < 0`. -/
theorem eval_ofProjCut_self_lt_zero {net : AcopfNetwork B E G} {m : ℕ}
    (clq : NetworkClique net (Fin m)) {y₀ : AcopfFlowVars B E G}
    (hnot : ¬ (clq.hermMatrix y₀).toMatrix.PosSemidef) : (ofProjCut clq y₀).eval y₀ < 0 := by
  rw [eval_eq_inner]
  change inner ℝ (projCutMatrix (clq.hermMatrix y₀)) (clq.hermMatrix y₀) < 0
  have hne : projCutMatrix (clq.hermMatrix y₀) ≠ 0 := projCutMatrix_eq_zero_iff.not.mpr hnot
  have hpos : 0 < ‖projCutMatrix (clq.hermMatrix y₀)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
  rw [projCut_eval_self, ← norm_sq_projCutMatrix_eq_sum_neg_sq]; linarith

end CliquePsdCut

namespace AcopfNetwork

section CuttingPlaneRelaxation
variable {B E G : Type*} [Fintype E] [Fintype G]

/-- Dynamic cutting-plane outer-approximation model $M$ augmenting $M_0$ with an active pool
`cuts : Set (CliquePsdCut net)` of sparse linear PSD clique inequalities. -/
def IsCutRelaxationFeasible (net : AcopfNetwork B E G) (cuts : Set (CliquePsdCut net))
    (y : AcopfFlowVars B E G) : Prop := net.IsM0Feasible y ∧ ∀ cut ∈ cuts, 0 ≤ cut.eval y

lemma isCutRelaxationFeasible_def (net : AcopfNetwork B E G) (cuts : Set (CliquePsdCut net))
    (y : AcopfFlowVars B E G) :
    net.IsCutRelaxationFeasible cuts y = (net.IsM0Feasible y ∧ ∀ cut ∈ cuts, 0 ≤ cut.eval y) := rfl

lemma isCutRelaxationFeasible_iff {net : AcopfNetwork B E G} {cuts : Set (CliquePsdCut net)}
    {y : AcopfFlowVars B E G} :
    net.IsCutRelaxationFeasible cuts y ↔ net.IsM0Feasible y ∧ ∀ cut ∈ cuts, 0 ≤ cut.eval y :=
  Iff.rfl

@[simp, grind =]
theorem isCutRelaxationFeasible_empty_iff {net : AcopfNetwork B E G} {y : AcopfFlowVars B E G} :
    net.IsCutRelaxationFeasible ∅ y ↔ net.IsM0Feasible y := by
  rw [isCutRelaxationFeasible_def]; simp

/-- Optimal value of the dynamic clique cutting-plane relaxation $M$ in `EReal`. -/
noncomputable def cutRelaxationOptVal (net : AcopfNetwork B E G)
    (cuts : Set (CliquePsdCut net)) : EReal :=
  net.optValOfSet {y | net.IsCutRelaxationFeasible cuts y}

lemma cutRelaxationOptVal_def (net : AcopfNetwork B E G) (cuts : Set (CliquePsdCut net)) :
    net.cutRelaxationOptVal cuts = sInf ((fun r : ℝ ↦ (r : EReal)) ''
      (net.objective '' {y | net.IsCutRelaxationFeasible cuts y})) := rfl

@[simp]
theorem cutRelaxationOptVal_empty (net : AcopfNetwork B E G) :
    net.cutRelaxationOptVal ∅ = net.m0OptVal := by
  rw [cutRelaxationOptVal_def, AcopfNetwork.m0OptVal_def]
  simp only [isCutRelaxationFeasible_empty_iff]

/-- Outer-approximation soundness: every `SDP-C` feasible solution `(y, X)` is feasible for
`IsCutRelaxationFeasible net cuts` for every pool `cuts : Set (CliquePsdCut net)` (including after
arbitrary cut additions or aged-cut removals). -/
theorem isCutRelaxationFeasible_of_isSdpComplexFeasible {net : AcopfNetwork B E G}
    (cuts : Set (CliquePsdCut net)) {y : AcopfFlowVars B E G} {X : Matrix B B ℂ}
    (h : net.IsSdpComplexFeasible y X) : net.IsCutRelaxationFeasible cuts y :=
  ⟨(AcopfNetwork.isSdpComplexFeasible_iff.mp h).1,
   fun cut _ ↦ cut.eval_nonneg_of_isSdpComplexFeasible h⟩

/-- Soundness of combined cut-dropping and cut-addition: every `SDP-C` feasible solution `(y, X)`
remains feasible for `IsCutRelaxationFeasible net (kept ∪ added)` across any retained pool `kept`
and newly generated cut pool `added`. -/
theorem isCutRelaxationFeasible_union_of_isSdpComplexFeasible {net : AcopfNetwork B E G}
    (kept added : Set (CliquePsdCut net)) {y : AcopfFlowVars B E G} {X : Matrix B B ℂ}
    (h : net.IsSdpComplexFeasible y X) : net.IsCutRelaxationFeasible (kept ∪ added) y :=
  net.isCutRelaxationFeasible_of_isSdpComplexFeasible (kept ∪ added) h

/-- Monotonicity of `cutRelaxationOptVal` under cut-pool inclusion `cuts₁ ⊆ cuts₂` (and dual
validity of cut dropping `cuts₁ ⊆ cuts₂`). -/
theorem cutRelaxationOptVal_mono {net : AcopfNetwork B E G}
    {cuts₁ cuts₂ : Set (CliquePsdCut net)} (hsub : cuts₁ ⊆ cuts₂) :
    net.cutRelaxationOptVal cuts₁ ≤ net.cutRelaxationOptVal cuts₂ := by
  rw [cutRelaxationOptVal_def, cutRelaxationOptVal_def,
    ← AcopfNetwork.optValOfSet_def, ← AcopfNetwork.optValOfSet_def]
  exact AcopfNetwork.optValOfSet_anti fun _ hy ↦
    ⟨(isCutRelaxationFeasible_iff.mp hy).1,
     fun cut hcut ↦ (isCutRelaxationFeasible_iff.mp hy).2 cut (hsub hcut)⟩

/-- Strict separation of a non-PSD clique iterate `y₀`: adding either the minimum-eigenvector cut
or the Frobenius-projection cut removes `y₀` from the feasible region while preserving all `SDP-C`
feasible solutions. -/
theorem not_isCutRelaxationFeasible_insert_eigen_and_proj {net : AcopfNetwork B E G}
    (cuts : Set (CliquePsdCut net)) {m : ℕ} [NeZero m] (clq : NetworkClique net (Fin m))
    {y₀ : AcopfFlowVars B E G} (hnot : ¬ (clq.hermMatrix y₀).toMatrix.PosSemidef) :
    ¬ net.IsCutRelaxationFeasible (insert (CliquePsdCut.ofEigenCut clq y₀) cuts) y₀ ∧
    ¬ net.IsCutRelaxationFeasible (insert (CliquePsdCut.ofProjCut clq y₀) cuts) y₀ :=
  ⟨fun h ↦ by linarith [(isCutRelaxationFeasible_iff.mp h).2 _ (Set.mem_insert _ _),
      CliquePsdCut.eval_ofEigenCut_self_lt_zero clq hnot],
   fun h ↦ by linarith [(isCutRelaxationFeasible_iff.mp h).2 _ (Set.mem_insert _ _),
      CliquePsdCut.eval_ofProjCut_self_lt_zero clq hnot]⟩

/-- Automatic $3$-cycle Frobenius robustness on linear-flow feasible iterates: because
`IsLinearFlowFeasible` enforces `0 ≤ (net.vMin k) ^ 2 ≤ y₀.vSq k`, any $3$-cycle clique
`clq : NetworkClique net (Fin 3)` has nonnegative trace on `y₀`, so
`-ε < minEigenvalue (clq.hermMatrix y₀)` (`ε > 0`) implies
`Metric.infDist (clq.hermMatrix y₀) (ProperCone.hermPsdCone (Fin 3)) ≤ Real.sqrt 2 * ε` with no
extra trace hypothesis. -/
theorem threeCycle_infDist_hermPsdCone_le_sqrt_two_mul_of_isLinearFlowFeasible
    {net : AcopfNetwork B E G} (clq : NetworkClique net (Fin 3))
    {y₀ : AcopfFlowVars B E G} (hy₀ : net.IsLinearFlowFeasible y₀)
    {ε : ℝ} (hε : 0 < ε) (hmin : -ε < minEigenvalue (clq.hermMatrix y₀)) :
    Metric.infDist (clq.hermMatrix y₀)
        (ProperCone.hermPsdCone (Fin 3) : Set (Matrix.HermFrobenius (Fin 3))) ≤
      Real.sqrt 2 * ε := by
  have htr : 0 ≤ ((clq.hermMatrix y₀).toMatrix.trace).re := by
    rw [Matrix.trace, Complex.re_sum]
    exact Finset.sum_nonneg fun i _ ↦ by
      rw [Matrix.diag_apply, clq.re_hermMatrix_diag]
      exact net.vSq_nonneg_of_isLinearFlowFeasible hy₀ (clq.bus i)
  exact infDist_hermPsdCone_fin3_le_sqrt_two_mul hε htr hmin

/-- Automatic $3$-cycle Frobenius robustness on $M_0$-feasible iterates: derived directly from
`threeCycle_infDist_hermPsdCone_le_sqrt_two_mul_of_isLinearFlowFeasible`. -/
theorem threeCycle_infDist_hermPsdCone_le_sqrt_two_mul {net : AcopfNetwork B E G}
    (clq : NetworkClique net (Fin 3)) {y₀ : AcopfFlowVars B E G} (hy₀ : net.IsM0Feasible y₀)
    {ε : ℝ} (hε : 0 < ε) (hmin : -ε < minEigenvalue (clq.hermMatrix y₀)) :
    Metric.infDist (clq.hermMatrix y₀)
        (ProperCone.hermPsdCone (Fin 3) : Set (Matrix.HermFrobenius (Fin 3))) ≤
      Real.sqrt 2 * ε :=
  net.threeCycle_infDist_hermPsdCone_le_sqrt_two_mul_of_isLinearFlowFeasible
    clq (AcopfNetwork.isM0Feasible_iff.mp hy₀).1 hε hmin

/-- Complete optimal-value hierarchy across all ACOPF formulations and relaxations:
`linearFlowOptVal ≤ m0OptVal ≤ cutRelaxationOptVal cuts ≤ sdpComplexOptVal = sdpCrOptVal ≤
sdpRealOptVal ≤ acopfRealOptVal = acopfComplexOptVal`. -/
theorem relaxation_hierarchy_optVal (net : AcopfNetwork B E G)
    (cuts : Set (CliquePsdCut net)) :
    net.linearFlowOptVal ≤ net.m0OptVal ∧ net.m0OptVal ≤ net.cutRelaxationOptVal cuts ∧
    net.cutRelaxationOptVal cuts ≤ net.sdpComplexOptVal ∧
    net.sdpComplexOptVal = net.sdpCrOptVal ∧ net.sdpComplexOptVal ≤ net.sdpRealOptVal ∧
    net.sdpRealOptVal ≤ net.acopfRealOptVal ∧ net.acopfComplexOptVal = net.acopfRealOptVal :=
  ⟨net.linearFlowOptVal_le_m0OptVal,
   by simpa only [cutRelaxationOptVal_empty] using
        net.cutRelaxationOptVal_mono (Set.empty_subset cuts),
   by rw [cutRelaxationOptVal_def, AcopfNetwork.sdpComplexOptVal_def,
        ← AcopfNetwork.optValOfSet_def, ← AcopfNetwork.optValOfSet_def]
      exact AcopfNetwork.optValOfSet_anti fun _ ⟨_, hX⟩ ↦
        net.isCutRelaxationFeasible_of_isSdpComplexFeasible cuts hX,
   net.sdpCrOptVal_eq_sdpComplexOptVal.symm, net.sdpComplexOptVal_le_sdpRealOptVal,
   net.sdpRealOptVal_le_acopfRealOptVal, net.acopfComplexOptVal_eq_acopfRealOptVal⟩

end CuttingPlaneRelaxation
end AcopfNetwork

/-! ### Physical 3-bus triangle AC network and joint intended-domain non-vacuity -/

/-- Concrete physical 3-bus (`Fin 3`), 3-branch triangle (`0 → 1 → 2 → 0`), 3-generator AC power
network with positive voltage limits (`0.9 ≤ |V_k| ≤ 1.1`), non-zero branch conductances (`g = 1`)
and inductive susceptances (`b = -2`), finite `1.0` MVA thermal limits, strictly positive active
and reactive loads at every bus, and strictly convex quadratic generator costs `(p + 5) ^ 2`. -/
noncomputable def threeBusTriangleNet : AcopfNetwork (Fin 3) (Fin 3) (Fin 3) where
  src := ![0, 1, 2]; dst := ![1, 2, 0]; genBus g := g
  src_ne_dst e := by fin_cases e <;> decide
  pLoad := ![1, 87 / 100, 117 / 100]; qLoad := ![1 / 5, 24 / 100, 14 / 100]
  vMin _ := 9 / 10; vMax _ := 11 / 10
  gkk _ := 1; bkk _ := -2; gkm _ := -1; bkm _ := 2
  gmk _ := -1; bmk _ := 2; gmm _ := 1; bmm _ := -2
  uCap _ := ENNReal.ofReal 1
  pGenMin _ := 0; pGenMax _ := 2; qGenMin _ := -1; qGenMax _ := 1; cost _ p := (p + 5) ^ 2

/-- The 3-cycle triangle clique `{0, 1, 2}` of `threeBusTriangleNet`. -/
def threeBusTriangleClique : NetworkClique threeBusTriangleNet (Fin 3) where
  bus := Function.Embedding.refl (Fin 3)
  edge i j _ :=
    match i, j with
    | 0, 1 => 0 | 1, 0 => 0 | 1, 2 => 1 | 2, 1 => 1 | 2, 0 => 2 | 0, 2 => 2 | _, _ => 0
  edge_symm i j h := by fin_cases i <;> fin_cases j <;> simp_all
  edge_endpoints i j h := by
    fin_cases i <;> fin_cases j <;> (try contradiction) <;> simp [threeBusTriangleNet]

/-- Complex bus voltage phasors $V = (1, 1 + \frac{1}{10}j, 1 - \frac{1}{10}j)$ with non-zero
phase shifts on every branch of `threeBusTriangleNet`. -/
noncomputable def threeBusPhasor : Fin 3 → ℂ := ![⟨1, 0⟩, ⟨1, 1 / 10⟩, ⟨1, -(1 / 10)⟩]

/-- AC-exact operational flow variables generated by `threeBusPhasor` on `threeBusTriangleNet`. -/
noncomputable def threeBusFlowVars : AcopfFlowVars (Fin 3) (Fin 3) (Fin 3) where
  pGen := ![1, 3 / 2, 3 / 5]; qGen := ![1 / 5, 0, 1 / 2]
  pFrom := ![-(1 / 5), 21 / 50, -(19 / 100)]; pTo := ![21 / 100, -(19 / 50), 1 / 5]
  qFrom := ![1 / 10, -(4 / 25), 3 / 25]; qTo := ![-(2 / 25), 6 / 25, -(1 / 10)]
  c := ![1, 99 / 100, 1]; s := ![-(1 / 10), 1 / 5, -(1 / 10)]; vSq := ![1, 101 / 100, 101 / 100]

/-- Non-PSD $M_0$-feasible flow iterate on `threeBusTriangleNet` ($v_k^{(2)} = 1$, $c_e = 6/5$,
$s_e = 0$) strictly separated by both the 3-cycle eigenvector cut and 3-cycle projection cut. -/
noncomputable def threeBusViolatedFlowVars : AcopfFlowVars (Fin 3) (Fin 3) (Fin 3) where
  pGen := ![3 / 5, 47 / 100, 77 / 100]; qGen := ![-(3 / 5), -(14 / 25), -(33 / 50)]
  pFrom := ![-(1 / 5), -(1 / 5), -(1 / 5)]; pTo := ![-(1 / 5), -(1 / 5), -(1 / 5)]
  qFrom := ![-(2 / 5), -(2 / 5), -(2 / 5)]; qTo := ![-(2 / 5), -(2 / 5), -(2 / 5)]
  c := ![6 / 5, 6 / 5, 6 / 5]; s := ![0, 0, 0]; vSq := ![1, 1, 1]

/-- `threeBusFlowVars` and `threeBusPhasor` form an `ACOPF-C` feasible operating point on
`threeBusTriangleNet`. -/
theorem isAcopfComplexFeasible_threeBusTriangleNet :
    threeBusTriangleNet.IsAcopfComplexFeasible threeBusFlowVars threeBusPhasor := by
  refine AcopfNetwork.isAcopfComplexFeasible_iff_re_im.mpr
    ⟨AcopfNetwork.isM0Feasible_iff.mpr
      ⟨AcopfNetwork.isLinearFlowFeasible_iff.mpr
        ⟨fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_, ?_⟩, fun e ↦ ?_⟩,
     fun k ↦ ?_, fun e ↦ ?_, fun e ↦ ?_⟩
  · fin_cases k <;> norm_num [threeBusTriangleNet, threeBusFlowVars]
  · fin_cases k <;> simp [threeBusTriangleNet, threeBusFlowVars, Fin.sum_univ_three] <;> norm_num
  · fin_cases k <;> simp [threeBusTriangleNet, threeBusFlowVars, Fin.sum_univ_three] <;> norm_num
  · refine ⟨fun e ↦ ?_, fun e ↦ ?_, fun e ↦ ?_, fun e ↦ ?_, fun g ↦ ?_⟩ <;>
      (first | fin_cases e | fin_cases g) <;> norm_num [threeBusTriangleNet, threeBusFlowVars]
  · rw [show threeBusTriangleNet.uCap e = ENNReal.ofReal 1 from rfl,
      ← ENNReal.ofReal_pow zero_le_one]
    fin_cases e <;> exact ENNReal.ofReal_le_ofReal (by norm_num [threeBusFlowVars])
  · fin_cases k <;>
      (rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
       norm_num [threeBusFlowVars, threeBusPhasor])
  · fin_cases e <;> norm_num [threeBusTriangleNet, threeBusFlowVars, threeBusPhasor]
  · fin_cases e <;> norm_num [threeBusTriangleNet, threeBusFlowVars, threeBusPhasor]

/-- `threeBusViolatedFlowVars` is $M_0$-feasible on `threeBusTriangleNet`, yet its 3-cycle matrix
`threeBusTriangleClique.hermMatrix threeBusViolatedFlowVars` is not positive semidefinite. -/
theorem isM0Feasible_and_not_posSemidef_threeBusViolatedFlowVars :
    threeBusTriangleNet.IsM0Feasible threeBusViolatedFlowVars ∧
    ¬ (threeBusTriangleClique.hermMatrix threeBusViolatedFlowVars).toMatrix.PosSemidef := by
  refine ⟨AcopfNetwork.isM0Feasible_iff.mpr
    ⟨AcopfNetwork.isLinearFlowFeasible_iff.mpr
      ⟨fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_, ?_⟩, fun e ↦ ?_⟩, fun hpsd ↦ ?_⟩
  · fin_cases k <;> norm_num [threeBusTriangleNet, threeBusViolatedFlowVars]
  · fin_cases k <;>
      simp [threeBusTriangleNet, threeBusViolatedFlowVars, Fin.sum_univ_three] <;> norm_num
  · fin_cases k <;>
      simp [threeBusTriangleNet, threeBusViolatedFlowVars, Fin.sum_univ_three] <;> norm_num
  · refine ⟨fun e ↦ ?_, fun e ↦ ?_, fun e ↦ ?_, fun e ↦ ?_, fun g ↦ ?_⟩ <;>
      (first | fin_cases e | fin_cases g) <;>
      norm_num [threeBusTriangleNet, threeBusViolatedFlowVars]
  · rw [show threeBusTriangleNet.uCap e = ENNReal.ofReal 1 from rfl,
      ← ENNReal.ofReal_pow zero_le_one]
    fin_cases e <;> exact ENNReal.ofReal_le_ofReal (by norm_num [threeBusViolatedFlowVars])
  · have hnn := hpsd.re_dotProduct_nonneg ![1, -1, 0]
    set X := (threeBusTriangleClique.hermMatrix threeBusViolatedFlowVars).toMatrix
    have h00 : X 0 0 = 1 := by
      simp [X, NetworkClique.rawMatrix_diag, threeBusTriangleClique, threeBusViolatedFlowVars]
    have h11 : X 1 1 = 1 := by
      simp [X, NetworkClique.rawMatrix_diag, threeBusTriangleClique, threeBusViolatedFlowVars]
    have h01 : X 0 1 = ((6 / 5 : ℝ) : ℂ) := by
      have hne : (0 : Fin 3) ≠ 1 := by decide
      have hsrc : threeBusTriangleNet.src (threeBusTriangleClique.edge 0 1 hne) =
          threeBusTriangleClique.bus 0 := rfl
      simp only [X, NetworkClique.toMatrix_hermMatrix, NetworkClique.rawMatrix, Matrix.of_apply,
        hne, ↓reduceDIte, hsrc, ↓reduceIte]
      apply Complex.ext <;> norm_num [threeBusTriangleClique, threeBusViolatedFlowVars]
    have h10 : X 1 0 = ((6 / 5 : ℝ) : ℂ) := by
      rw [isHermitian_apply_swap hpsd.isHermitian 0 1, h01, Complex.conj_ofReal]
    have hcalc : (star (![1, -1, 0] : Fin 3 → ℂ) ⬝ᵥ (X *ᵥ ![1, -1, 0])).re = -(2 / 5) := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_zero,
        add_zero, Pi.star_apply, star_one, star_neg, h00, h01, h10, h11]
      norm_num
    rw [RCLike.re_eq_complex_re, hcalc] at hnn; linarith

/-- Joint intended-domain non-vacuity on `threeBusTriangleNet`: positive voltage bounds, non-zero
conductances and susceptances, finite thermal capacities, positive loads, non-zero branch phase
shifts, simultaneous inhabitation of `ACOPF-C`, `ACOPF-R`, `SDP-R`, `SDP-C`, `SDP-CR`, $M_0$, and
the 3-cycle clique cutting-plane relaxation, finiteness (`≠ ⊤` and `≠ ⊥`) of every optimal value,
and strict 3-cycle separation of `threeBusViolatedFlowVars`. -/
theorem threeBusTriangleNet_nonvacuity :
    let net := threeBusTriangleNet
    let cuts : Set (CliquePsdCut threeBusTriangleNet) :=
      {CliquePsdCut.ofEigenCut threeBusTriangleClique threeBusViolatedFlowVars,
       CliquePsdCut.ofProjCut threeBusTriangleClique threeBusViolatedFlowVars}
    (∀ k, 0 < net.vMin k ∧ net.vMin k < net.vMax k) ∧
    (∀ e, net.gkk e ≠ 0 ∧ net.gkm e ≠ 0 ∧ net.bkk e ≠ 0 ∧ net.bkm e ≠ 0 ∧
      0 < net.uCap e ∧ net.uCap e < ⊤) ∧
    (∀ k, 0 < net.pLoad k ∧ 0 < net.qLoad k) ∧ (∀ e, threeBusFlowVars.s e ≠ 0) ∧
    (threeBusPhasor 1).im ≠ 0 ∧ (threeBusPhasor 2).im ≠ 0 ∧
    net.IsAcopfComplexFeasible threeBusFlowVars threeBusPhasor ∧
    net.IsAcopfRealFeasible threeBusFlowVars
      (fun k ↦ (threeBusPhasor k).re) (fun k ↦ (threeBusPhasor k).im) ∧
    (∃ W, net.IsSdpRealFeasible threeBusFlowVars W) ∧
    (∃ X, net.IsSdpComplexFeasible threeBusFlowVars X) ∧
    (∃ M, net.IsSdpCrFeasible threeBusFlowVars M) ∧
    net.IsM0Feasible threeBusFlowVars ∧ net.IsCutRelaxationFeasible cuts threeBusFlowVars ∧
    net.IsM0Feasible threeBusViolatedFlowVars ∧
    ¬ net.IsCutRelaxationFeasible cuts threeBusViolatedFlowVars ∧
    net.m0OptVal ≠ ⊤ ∧ net.m0OptVal ≠ ⊥ ∧
    net.cutRelaxationOptVal cuts ≠ ⊤ ∧ net.cutRelaxationOptVal cuts ≠ ⊥ ∧
    net.sdpComplexOptVal ≠ ⊤ ∧ net.sdpComplexOptVal ≠ ⊥ ∧
    net.sdpCrOptVal ≠ ⊤ ∧ net.sdpCrOptVal ≠ ⊥ ∧
    net.sdpRealOptVal ≠ ⊤ ∧ net.sdpRealOptVal ≠ ⊥ ∧
    net.acopfComplexOptVal ≠ ⊤ ∧ net.acopfComplexOptVal ≠ ⊥ ∧
    net.acopfRealOptVal ≠ ⊤ ∧ net.acopfRealOptVal ≠ ⊥ := by
  intro net cuts
  have hAcC := isAcopfComplexFeasible_threeBusTriangleNet
  have hM0 := (AcopfNetwork.isAcopfComplexFeasible_iff.mp hAcC).1
  have hAcR := AcopfNetwork.isAcopfComplexFeasible_iff_isAcopfRealFeasible.mp hAcC
  have hSdpC := AcopfNetwork.isSdpComplexFeasible_vecMulVec hAcC
  have hSdpR := AcopfNetwork.isSdpRealFeasible_vecMulVec hAcR
  have hSdpCr := AcopfNetwork.isSdpCrFeasible_realify_iff.mpr hSdpC
  have hCut := net.isCutRelaxationFeasible_of_isSdpComplexFeasible cuts hSdpC
  obtain ⟨hViolM0, hViolNotPsd⟩ := isM0Feasible_and_not_posSemidef_threeBusViolatedFlowVars
  have hObjNonneg : ∀ y : AcopfFlowVars (Fin 3) (Fin 3) (Fin 3), 0 ≤ net.objective y := fun y ↦ by
    rw [AcopfNetwork.objective_def]; exact Finset.sum_nonneg fun g _ ↦ sq_nonneg (y.pGen g + 5)
  have hFin : ∀ {v : EReal} {S : Set (AcopfFlowVars (Fin 3) (Fin 3) (Fin 3))},
      v = sInf ((fun r : ℝ ↦ (r : EReal)) '' (net.objective '' S)) →
      threeBusFlowVars ∈ S → v ≠ ⊤ ∧ v ≠ ⊥ := by
    intro v S hv hmem; rw [← AcopfNetwork.optValOfSet_def] at hv; subst hv
    exact ⟨(AcopfNetwork.optValOfSet_eq_top_iff.not).mpr (Set.nonempty_iff_ne_empty.mp ⟨_, hmem⟩),
      AcopfNetwork.optValOfSet_ne_bot_of_bddBelow fun y _ ↦ hObjNonneg y⟩
  have h0 := hFin (AcopfNetwork.m0OptVal_def net) hM0
  have h1 := hFin (AcopfNetwork.cutRelaxationOptVal_def net cuts) hCut
  have h2 := hFin (AcopfNetwork.sdpComplexOptVal_def net) ⟨_, hSdpC⟩
  have h3 := hFin (AcopfNetwork.sdpCrOptVal_def net) ⟨_, hSdpCr⟩
  have h4 := hFin (AcopfNetwork.sdpRealOptVal_def net) ⟨_, hSdpR⟩
  have h5 := hFin (AcopfNetwork.acopfComplexOptVal_def net) ⟨_, hAcC⟩
  have h6 := hFin (AcopfNetwork.acopfRealOptVal_def net) ⟨_, _, hAcR⟩
  refine ⟨fun k ↦ ?_, fun e ↦ ?_, fun k ↦ ?_, fun e ↦ ?_,
    by norm_num [threeBusPhasor], by norm_num [threeBusPhasor],
    hAcC, hAcR, ⟨_, hSdpR⟩, ⟨_, hSdpC⟩, ⟨_, hSdpCr⟩, hM0, hCut, hViolM0, fun hFeasCut ↦ ?_,
    h0.1, h0.2, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, h5.1, h5.2, h6.1, h6.2⟩
  · fin_cases k <;> norm_num [net, threeBusTriangleNet]
  · fin_cases e <;> refine ⟨?_, ?_, ?_, ?_, ENNReal.ofReal_pos.mpr zero_lt_one,
      ENNReal.ofReal_lt_top⟩ <;> norm_num [net, threeBusTriangleNet]
  · fin_cases k <;> norm_num [net, threeBusTriangleNet]
  · fin_cases e <;> norm_num [threeBusFlowVars]
  · linarith [(AcopfNetwork.isCutRelaxationFeasible_iff.mp hFeasCut).2
        (CliquePsdCut.ofEigenCut threeBusTriangleClique threeBusViolatedFlowVars)
        (Set.mem_insert _ _),
      CliquePsdCut.eval_ofEigenCut_self_lt_zero threeBusTriangleClique hViolNotPsd]

end Papers.arxiv_2510_21698
