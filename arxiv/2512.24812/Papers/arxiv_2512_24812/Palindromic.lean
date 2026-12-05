module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Castorrini and Théophile Dolmaire,
   "Four collapsing one-dimensional particles: a dynamical system approach of the spherical
   billiard reduction", arXiv:2512.24812 (v2), https://arxiv.org/abs/2512.24812. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Algebra.CubicDiscriminant
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Papers.arxiv_2512_24812.PiecewiseLinear

/-!
# Palindromic Periodic Words, Characteristic Polynomials, and Schur-Cohn Bounds

Periodic word orbits (`IsPeriodicWordPoint`), local asymptotic stability on $X$
(`IsLocallyStableWordPoint`), palindromic half-period feasibility reduction
(`followsWord_palindromic_of_neg_eig`, `isPeriodicWordPoint_palindromic_of_neg_eig`), openness of
cone-itinerary cylinders (`isOpen_followsWord`), $3 \times 3$ characteristic-polynomial and Kalman
determinant tools (`charpoly_fin_three_eq_cubic`, `cubic_discr_of_factor`,
`charpoly_sq_of_charpoly`, `det_kalman_eq_zero_of_eig_orth`), and the Schur-Cohn root-modulus
criterion (`quadratic_roots_norm_lt_iff`) for Castorrini & Dolmaire, `arXiv:2512.24812v2`
(under standard Lean axioms). Source discrepancies: none.
-/

@[expose] public section
open Filter Matrix Polynomial
open scoped Matrix RealInnerProductSpace Topology
namespace Papers.arxiv_2512_24812
noncomputable section
local notation "M3" => Matrix (Fin 3) (Fin 3) ℝ

/-! ### Periodic word points, local asymptotic stability, and palindromic reduction -/

/-- A point $u \in X$ generates the periodic symbolic orbit with word $w$ if $u \in [w]$ and
$\widehat{\mathfrak{P}}_r^{|w|}(u) = u$. -/
def IsPeriodicWordPoint (r : ℝ) (w : List BranchSymbol) (u : Vec3) : Prop :=
  u ∈ symbolicCylinder r w ∧ (sphericalBToB r)^[w.length] u = u
theorem isPeriodicWordPoint_def (r : ℝ) (w : List BranchSymbol) (u : Vec3) :
    IsPeriodicWordPoint r w u ↔ u ∈ symbolicCylinder r w ∧ (sphericalBToB r)^[w.length] u = u :=
  Iff.rfl
@[simp, grind =] theorem isPeriodicWordPoint_iff (r : ℝ) (w : List BranchSymbol) (u : Vec3) :
    IsPeriodicWordPoint r w u ↔ u ∈ symbolicCylinder r w ∧ (sphericalBToB r)^[w.length] u = u :=
  Iff.rfl

/-- Local asymptotic stability (Lyapunov + local attraction in $X$) of a periodic point $u$. -/
def IsLocallyStableWordPoint (r : ℝ) (w : List BranchSymbol) (u : Vec3) : Prop :=
  IsPeriodicWordPoint r w u ∧ (∀ ε > 0, ∃ δ > 0, ∀ v ∈ billiardDomainX, dist v u < δ → ∀ m : ℕ,
  dist ((sphericalBToB r)^[m * w.length] v) u < ε) ∧ (∃ δ > 0, ∀ v ∈ billiardDomainX, dist v u < δ
  → Tendsto (fun m : ℕ ↦ (sphericalBToB r)^[m * w.length] v) atTop (nhds u))
theorem isLocallyStableWordPoint_def (r : ℝ) (w : List BranchSymbol) (u : Vec3) :
    IsLocallyStableWordPoint r w u ↔ IsPeriodicWordPoint r w u ∧ (∀ ε > 0, ∃ δ > 0, ∀ v ∈
      billiardDomainX, dist v u < δ → ∀ m, dist ((sphericalBToB r)^[m * w.length] v) u < ε) ∧
      (∃ δ > 0, ∀ v ∈ billiardDomainX, dist v u < δ → Tendsto (fun m ↦
        (sphericalBToB r)^[m * w.length] v) atTop (nhds u)) := Iff.rfl
@[simp, grind =] theorem isLocallyStableWordPoint_iff (r : ℝ) (w : List BranchSymbol) (u : Vec3)
    : IsLocallyStableWordPoint r w u ↔ IsPeriodicWordPoint r w u ∧ (∀ ε > 0, ∃ δ > 0, ∀ v ∈
      billiardDomainX, dist v u < δ → ∀ m, dist ((sphericalBToB r)^[m * w.length] v) u < ε) ∧
      (∃ δ > 0, ∀ v ∈ billiardDomainX, dist v u < δ → Tendsto (fun m ↦
        (sphericalBToB r)^[m * w.length] v) atTop (nhds u)) := Iff.rfl

/-- Every word matrix has nonzero determinant when $r \neq 0$. -/
theorem det_wordMatrix_ne_zero {r : ℝ} (hr : r ≠ 0) (w : List BranchSymbol) :
    (wordMatrix r w).det ≠ 0 := by
  induction w with | nil => simp | cons s w ih => simp [ih, det_bToBMatrix_ne_zero hr]

/-- Positive scalar invariance of `FollowsWord`. -/
theorem followsWord_smul_of_pos {r c : ℝ} {w : List BranchSymbol} {u : Vec3} (hc : 0 < c) (hw :
    FollowsWord r w u) : FollowsWord r w (c • u) := by
  induction w generalizing u with | nil => exact followsWord_nil r _ | cons s w ih =>
    rw [followsWord_cons_iff] at hw ⊢
    exact ⟨smul_mem_branchCone hc hw.1, by rw [piecewiseBToB_smul, abs_of_pos hc]; exact ih hw.2⟩

/-- Concatenation formula for `FollowsWord`. -/
@[grind =] theorem followsWord_append_iff (r : ℝ) (w₁ w₂ : List BranchSymbol) (u : Vec3) :
    FollowsWord r (w₁ ++ w₂) u ↔ FollowsWord r w₁ u ∧ FollowsWord r w₂ ((piecewiseBToB
    r)^[w₁.length] u) := by induction w₁ generalizing u with | nil => simp | cons s w₁ ih =>
  simp [followsWord_cons_iff, ih, Function.iterate_succ_apply, and_assoc]

/-- Every nonempty-word periodic point ($0 < r$) lies in `posBilliardDomainX` and is a positive
eigenvector of `wordMatrix r w`. -/
theorem IsPeriodicWordPoint.properties {r : ℝ} {w : List BranchSymbol} {u : Vec3} (hr : 0 < r) (hw
    : w ≠ []) (hp : IsPeriodicWordPoint r w u) : u ∈ posBilliardDomainX ∧ ‖u‖ = 1 ∧ orientVec u = u
    ∧ u ∈ branchCone r (w[0]'(List.length_pos_iff.mpr hw)) ∧ FollowsWord r w u ∧ 0 < ‖matAct
    (wordMatrix r w) u‖ ∧ matAct (wordMatrix r w) u = ‖matAct (wordMatrix r w) u‖ • u := by
  rcases hp with ⟨hcyl, hfix⟩; rcases (mem_symbolicCylinder_iff_followsWord hr w u).mp hcyl with
    ⟨huX, hfw⟩; obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (List.length_pos_iff.mpr hw).ne'
  have hiterX (n : ℕ) : (sphericalBToB r)^[n] u ∈ billiardDomainX := Nat.rec huX (fun n ih ↦ by
    rw [Function.iterate_succ_apply']; exact sphericalBToB_mem_billiardDomainX hr ih) n
  have hposX : u ∈ posBilliardDomainX := by
    rw [← hfix, hk, Function.iterate_succ_apply']
    exact sphericalBToB_mem_posBilliardDomainX hr (hiterX k)
  rcases (mem_posBilliardDomainX_iff u).mp hposX with ⟨hnorm, hx_nn, _⟩
  have hcone0 := hfw 0 (List.length_pos_iff.mpr hw)
  have hox : 0 < (orientVec u) 0 := (branchCone_subset_openQuadrantCone r _ hcone0).1
  have horient : orientVec u = u := orientVec_eq_self_of_pos (lt_of_le_of_ne hx_nn fun hx0 ↦ by
    rw [orientVec_def] at hox; split_ifs at hox <;> simp [← hx0] at hox)
  rw [horient] at hcone0 hfw
  have hM : 0 < ‖matAct (wordMatrix r w) u‖ := norm_pos_iff.mpr (matAct_ne_zero_of_det_ne_zero
    (det_wordMatrix_ne_zero hr.ne' w) (by rw [← norm_pos_iff, hnorm]; exact zero_lt_one))
  rw [sphericalBToB_iterate_of_followsWord hnorm hfw] at hfix
  refine ⟨hposX, hnorm, horient, hcone0, hfw, hM, ?_⟩; conv_lhs =>
    rw [← one_smul ℝ (matAct (wordMatrix r w) u), ← mul_inv_cancel₀ hM.ne', mul_smul, hfix]

/-- Conjugation of `wordMatrix` under `BranchSymbol.swap13` and `revMatrixJ`. -/
@[simp, grind =] theorem wordMatrix_map_swap13 (r : ℝ) (w : List BranchSymbol) : wordMatrix r
    (w.map BranchSymbol.swap13) = revMatrixJ * wordMatrix r w * revMatrixJ := by
  induction w with | nil => simp | cons s w ih =>
    simp only [List.map_cons, wordMatrix_cons, ih, ← revMatrixJ_conj_bToBMatrix, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc revMatrixJ revMatrixJ, revMatrixJ_mul_self, Matrix.one_mul]

/-- Matrix factorization `(revMatrixJ * wordMatrix r w) ^ 2` for a palindromic doubled word. -/
theorem wordMatrix_append_map_swap13 (r : ℝ) (w : List BranchSymbol) : wordMatrix r (w ++ w.map
    BranchSymbol.swap13) = (revMatrixJ * wordMatrix r w) ^ 2 := by
  rw [wordMatrix_append, wordMatrix_map_swap13, sq, Matrix.mul_assoc, Matrix.mul_assoc]

/-- Equivariance of `FollowsWord` under `particleRev` and `BranchSymbol.swap13`. -/
theorem followsWord_map_swap13_particleRev {r : ℝ} {w : List BranchSymbol} {u : Vec3} (hw :
    FollowsWord r w u) : FollowsWord r (w.map BranchSymbol.swap13) (particleRev u) := by
  induction w generalizing u with | nil => simp | cons s w ih =>
    rw [followsWord_cons_iff] at hw; have huR : particleRev u ∈ branchCone r s.swap13 := by
      rw [particleRev_mem_branchCone_iff, BranchSymbol.swap13_swap13]; exact hw.1
    rw [List.map_cons, followsWord_cons_iff, piecewiseBToB_eq_matAct_of_mem_branchCone huR,
      ← particleRev_matAct_bToBMatrix, ← piecewiseBToB_eq_matAct_of_mem_branchCone hw.1]
    exact ⟨huR, ih hw.2⟩

/-- Palindromic half-period feasibility reduction for negative eigenvectors of $J P_w$. -/
theorem followsWord_palindromic_of_neg_eig {r lam : ℝ} {w : List BranchSymbol} {u : Vec3} (hfw :
    FollowsWord r w u) (heig : matAct (revMatrixJ * wordMatrix r w) u = lam • u) (hlam : lam < 0) :
    FollowsWord r (w ++ w.map BranchSymbol.swap13) u ∧ (piecewiseBToB r)^[(w ++ w.map
    BranchSymbol.swap13).length] u = lam ^ 2 • u := by
  have hhalf : (piecewiseBToB r)^[w.length] u = (-lam) • particleRev u := by
    rw [piecewiseBToB_iterate_of_followsWord hfw, show matAct (wordMatrix r w) u =
      lam • matAct revMatrixJ u by rw [← matAct_smul, ← heig, ← matAct_mul, ← Matrix.mul_assoc,
        revMatrixJ_mul_self, Matrix.one_mul], particleRev_def]
    apply vec3_ext <;> simp [revMatrixJ_def]
  have hfw2 : FollowsWord r (w ++ w.map BranchSymbol.swap13) u := by
    rw [followsWord_append_iff, hhalf]
    exact ⟨hfw, followsWord_smul_of_pos (neg_pos.mpr hlam) (followsWord_map_swap13_particleRev hfw)⟩
  exact ⟨hfw2, by rw [piecewiseBToB_iterate_of_followsWord hfw2, wordMatrix_append_map_swap13, sq,
    matAct_mul, heig, matAct_smul, heig, smul_smul, ← sq]⟩

/-- Normalized periodic-orbit consequence of the palindromic half-period reduction. -/
theorem isPeriodicWordPoint_palindromic_of_neg_eig {r lam : ℝ} {w : List BranchSymbol} {u : Vec3}
    (hr : 0 < r) (hw : w ≠ []) (hfw : FollowsWord r w u) (heig : matAct (revMatrixJ * wordMatrix r
    w) u = lam • u) (hlam : lam < 0) :
    IsPeriodicWordPoint r (w ++ w.map BranchSymbol.swap13) (‖u‖⁻¹ • u) := by
  obtain ⟨hfw2, _⟩ := followsWord_palindromic_of_neg_eig hfw heig hlam
  have ho := branchCone_subset_openQuadrantCone r _ (hfw 0 (List.length_pos_iff.mpr hw))
  have hn : 0 < ‖u‖ := norm_pos_iff.mpr fun h0 ↦ by simp [h0] at ho
  set u₁ := ‖u‖⁻¹ • u; have hu₁_n : ‖u₁‖ = 1 := by simp [u₁, norm_smul, inv_mul_cancel₀ hn.ne']
  have hu₁_fw := followsWord_smul_of_pos (inv_pos.mpr hn) hfw2
  have hl2 := sq_pos_of_ne_zero hlam.ne
  rw [isPeriodicWordPoint_iff, mem_symbolicCylinder_iff_followsWord hr,
    orientVec_eq_self_of_pos (mul_pos (inv_pos.mpr hn) ho.1)]
  refine ⟨⟨(mem_billiardDomainX_iff u₁).mpr ⟨hu₁_n, Or.inl ⟨(mul_pos (inv_pos.mpr hn) ho.1).le,
    (mul_neg_of_pos_of_neg (inv_pos.mpr hn) ho.2).le⟩⟩, hu₁_fw⟩, ?_⟩
  have hM : matAct (wordMatrix r (w ++ w.map BranchSymbol.swap13)) u₁ = lam ^ 2 • u₁ := by
    rw [wordMatrix_append_map_swap13, sq, matAct_mul]
    simp only [u₁, matAct_smul, heig, smul_smul]; congr 1; ring
  rw [sphericalBToB_iterate_of_followsWord hu₁_n hu₁_fw, hM, norm_smul, Real.norm_eq_abs,
    abs_of_pos hl2, hu₁_n, mul_one, smul_smul, inv_mul_cancel₀ hl2.ne', one_smul]

/-! ### Linear algebra, characteristic polynomials, Kalman criterion, and Schur-Cohn bounds -/

/-- Additivity of `matAct` in the matrix argument. -/
theorem matAct_add_left (M N : M3) (u : Vec3) :
    matAct (M + N) u = matAct M u + matAct N u := by ext i; simp [matAct_def, Matrix.add_mulVec]

/-- Subtractivity of `matAct` in the matrix argument. -/
theorem matAct_sub_left (M N : M3) (u : Vec3) :
    matAct (M - N) u = matAct M u - matAct N u := by ext i; simp [matAct_def, Matrix.sub_mulVec]

/-- Scalar homogeneity of `matAct` in the matrix argument. -/
theorem matAct_smul_left (c : ℝ) (M : M3) (u : Vec3) :
    matAct (c • M) u = c • matAct M u := by ext i; simp [matAct_def, Matrix.smul_mulVec]

/-- Continuous linear map on `Vec3` induced by left multiplication by `M`. -/
def matActCLM (M : M3) : Vec3 →L[ℝ] Vec3 :=
  let f : Vec3 →ₗ[ℝ] Vec3 := ⟨⟨matAct M, matAct_add M⟩, matAct_smul M⟩
  { f with cont := f.continuous_of_finiteDimensional }

theorem matActCLM_def (M : M3) : matActCLM M =
    let f : Vec3 →ₗ[ℝ] Vec3 := ⟨⟨matAct M, matAct_add M⟩, matAct_smul M⟩
    { f with cont := f.continuous_of_finiteDimensional } := rfl

@[simp, grind =] theorem matActCLM_apply (M : M3) (u : Vec3) :
    matActCLM M u = matAct M u := rfl

/-- Power action on an eigenvector of `M`. -/
theorem matAct_pow_of_eig {M : M3} {lam : ℝ} {u : Vec3} (h : matAct M u = lam • u) (m : ℕ) :
    matAct (M ^ m) u = lam ^ m • u := Nat.rec (by simp) (fun m ih ↦ by
  rw [pow_succ', matAct_mul, ih, matAct_smul, h, smul_smul, ← pow_succ]) m

/-- Passing from an eigenvector of `M ^ 2` with eigenvalue `lam₀ ^ 2` to `M` when `-lam₀` is not a
root of `M.charpoly`. -/
theorem eig_of_sq_eig {M : M3} {lam₀ μ₀ : ℝ} {u : Vec3} (hsq : lam₀ ^ 2 = μ₀) (heig2 : matAct
    (M ^ 2) u = μ₀ • u) (hne : M.charpoly.eval (-lam₀) ≠ 0) : matAct M u = lam₀ • u := by
  have hfac : (Matrix.scalar (Fin 3) (-lam₀) - M) * (M - lam₀ • 1) = μ₀ • 1 - M ^ 2 := by
    rw [show Matrix.scalar (Fin 3) (-lam₀) = (-lam₀) • (1 : M3) by
      ext i j; by_cases hij : i = j <;> simp [hij], Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_one, smul_smul,
      ← pow_two, ← hsq]; ext i j; simp; ring
  have hsub : matAct (M - lam₀ • 1) u = 0 := by_contra fun h ↦
    matAct_ne_zero_of_det_ne_zero (by rwa [← Matrix.eval_charpoly]) h
      (by rw [← matAct_mul, hfac, matAct_sub_left, matAct_smul_left, matAct_one, heig2, sub_self])
  rwa [matAct_sub_left, matAct_smul_left, matAct_one, sub_eq_zero] at hsub

/-- Openness of the unnormalized cone-itinerary locus `{u | FollowsWord r w u}`. -/
theorem isOpen_followsWord (r : ℝ) (w : List BranchSymbol) :
    IsOpen { u : Vec3 | FollowsWord r w u } := by
  induction w with | nil => simp [isOpen_univ] | cons s w ih =>
    rw [show { u | FollowsWord r (s :: w) u } = branchCone r s ∩ matAct (bToBMatrix r s) ⁻¹' { v |
      FollowsWord r w v } by ext u; exact (followsWord_cons_iff r s w u).trans (and_congr_right fun
      hu ↦ by rw [piecewiseBToB_eq_matAct_of_mem_branchCone hu]; rfl)]
    exact (isOpen_branchCone r s).inter (ih.preimage (matActCLM _).continuous)

private lemma poly_eq_of_deg_three_eval {P₁ P₂ : ℝ[X]} (h1 : P₁.Monic) (hd1 : P₁.degree = 3) (h2 :
    P₂.Monic) (hd2 : P₂.degree = 3) {a b c : ℝ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (ha :
    P₁.eval a = P₂.eval a) (hb : P₁.eval b = P₂.eval b) (hc : P₁.eval c = P₂.eval c) : P₁ = P₂ := by
  by_contra hne; have hsub : P₁ - P₂ ≠ 0 := sub_ne_zero.mpr hne
  have hlt := degree_sub_lt_left (hd1.trans hd2.symm) h1.ne_zero (h1.leadingCoeff.trans
    h2.leadingCoeff.symm); rw [degree_eq_natDegree hsub, hd1] at hlt
  have hnd : ({a, b, c} : Finset ℝ).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simpa using ⟨hab, hac⟩),
      Finset.card_insert_of_notMem (by simpa using hbc), Finset.card_singleton]
  have hrts : ({a, b, c} : Finset ℝ).val ≤ (P₁ - P₂).roots :=
    (Multiset.le_iff_subset ({a, b, c} : Finset ℝ).nodup).mpr fun x hx ↦ by
      rw [mem_roots hsub, IsRoot.def, eval_sub, sub_eq_zero]
      rcases Finset.mem_insert.mp (Finset.mem_def.mpr hx) with rfl | hx <;> [exact ha; skip]
      rcases Finset.mem_insert.mp hx with rfl | hx <;> [exact hb; simp_all]
  exact absurd (((Multiset.card_le_card hrts).trans (card_roots' _)).trans (Nat.lt_succ_iff.mp
    (WithBot.coe_lt_coe.mp hlt))) (by rw [← Finset.card_def, hnd]; omega)

/-- Characterization of a $3 \times 3$ real characteristic polynomial by evaluation. -/
theorem charpoly_fin_three_eq_cubic {M : M3} {b c d : ℝ} (heval : ∀ t : ℝ, (Matrix.scalar (Fin 3) t
    - M).det = t ^ 3 + b * t ^ 2 + c * t + d) : M.charpoly = (⟨1, b, c, d⟩ : Cubic ℝ).toPoly :=
  poly_eq_of_deg_three_eval (Matrix.charpoly_monic M) (by simp) Cubic.monic_of_a_eq_one'
    (Cubic.degree_of_a_ne_zero' one_ne_zero) (by norm_num : (0 : ℝ) ≠ 1) (by norm_num : (0 : ℝ) ≠ 2)
    (by norm_num : (1 : ℝ) ≠ 2) (by simpa [Cubic.toPoly, Matrix.eval_charpoly] using heval 0)
    (by simpa [Cubic.toPoly, Matrix.eval_charpoly] using heval 1)
    (by simpa [Cubic.toPoly, Matrix.eval_charpoly] using heval 2)

/-- Discriminant identity for a factored monic cubic $(X - r_1)(X^2 + p X + q)$. -/
theorem cubic_discr_of_factor (r₁ p q : ℝ) : (⟨1, p - r₁, q - r₁ * p, -(r₁ * q)⟩ : Cubic ℝ).discr =
    (p ^ 2 - 4 * q) * (r₁ ^ 2 + p * r₁ + q) ^ 2 := by simp [Cubic.discr]; ring

/-- Evaluation relation between the characteristic polynomials of `M ^ 2` and `M`. -/
theorem eval_charpoly_sq (M : M3) (t : ℝ) : (M ^ 2).charpoly.eval (t ^ 2) = -M.charpoly.eval
    t * M.charpoly.eval (-t) := by
  have hmul : (Matrix.scalar (Fin 3) t - M) * (Matrix.scalar (Fin 3) t + M) =
      Matrix.scalar (Fin 3) (t ^ 2) - M ^ 2 := by
    rw [Matrix.mul_add, Matrix.sub_mul, Matrix.sub_mul, Matrix.scalar_comm t (Commute.all t) M, ←
      map_mul, ← sq, ← sq]; abel
  have hplus : (Matrix.scalar (Fin 3) t + M).det = -M.charpoly.eval (-t) := by
    rw [show Matrix.scalar (Fin 3) t + M = -(Matrix.scalar (Fin 3) (-t) - M) by
      ext i j; by_cases hij : i = j <;> simp [hij]; ring, Matrix.det_neg, Fintype.card_fin,
      Matrix.eval_charpoly]; ring
  have hdet := congrArg Matrix.det hmul; rw [Matrix.det_mul, ← Matrix.eval_charpoly M t, hplus,
    ← Matrix.eval_charpoly (M ^ 2) (t ^ 2)] at hdet; linarith

/-- Characteristic polynomial of $M^2$ when $\chi_M = (X - \lambda_0)(X^2 + p X + q)$. -/
theorem charpoly_sq_of_charpoly {M : M3} {lam₀ p q : ℝ} (hcp : M.charpoly = (X - C lam₀) * (X ^ 2 +
    C p * X + C q)) : (M ^ 2).charpoly = (X - C (lam₀ ^ 2)) * (X ^ 2 + C (2 * q - p ^ 2) * X + C (q
    ^ 2)) := by
  set P₂ : ℝ[X] := (X - C (lam₀ ^ 2)) * (X ^ 2 + C (2 * q - p ^ 2) * X + C (q ^ 2))
  have hP₂ : P₂ = (⟨1, 2 * q - p ^ 2 - lam₀ ^ 2, q ^ 2 - lam₀ ^ 2 * (2 * q - p ^ 2),
      -(lam₀ ^ 2 * q ^ 2)⟩ : Cubic ℝ).toPoly := by
    dsimp [P₂, Cubic.toPoly]; simp only [map_one, map_sub, map_mul, map_neg, map_pow]; ring
  have hev (t : ℝ) : (M ^ 2).charpoly.eval (t ^ 2) = P₂.eval (t ^ 2) := by
    rw [eval_charpoly_sq]; simp [P₂, hcp]; ring
  exact poly_eq_of_deg_three_eval (Matrix.charpoly_monic _) (by simp)
    (hP₂ ▸ Cubic.monic_of_a_eq_one') (hP₂ ▸ Cubic.degree_of_a_ne_zero' one_ne_zero) (by norm_num :
    (0 : ℝ) ≠ 1) (by norm_num : (0 : ℝ) ≠ 4) (by norm_num : (1 : ℝ) ≠ 4) (by simpa using hev 0)
    (by simpa using hev 1) (by have := hev 2; norm_num at this; exact this)

/-- Linear-quadratic factorization of `M.charpoly` around a real root `r₀`. -/
theorem charpoly_factor_of_isRoot {M : M3} {r₀ : ℝ} (hr₀ : M.charpoly.eval r₀ = 0) :
    ∃ p q : ℝ, M.charpoly = (X - C r₀) * (X ^ 2 + C p * X + C q) := by
  have hmon := Matrix.charpoly_monic M; have hdeg : M.charpoly.natDegree = 3 := by simp
  set b := M.charpoly.coeff 2; set c := M.charpoly.coeff 1; set d := M.charpoly.coeff 0
  have hcub : M.charpoly = X ^ 3 + C b * X ^ 2 + C c * X + C d := by
    have hc3 : M.charpoly.coeff 3 = 1 := by
      have hc := hmon.leadingCoeff; rw [leadingCoeff, hdeg] at hc; exact hc
    simpa [Cubic.equiv, Cubic.toPoly, hc3, b, c, d] using (congrArg Subtype.val ((Cubic.equiv (R :=
      ℝ)).right_inv ⟨M.charpoly, by rw [degree_eq_natDegree hmon.ne_zero, hdeg]; rfl⟩)).symm
  refine ⟨b + r₀, c + b * r₀ + r₀ ^ 2, ?_⟩; have hd : d = -r₀ * (c + b * r₀ + r₀ ^ 2) := by
    rw [hcub] at hr₀; simp at hr₀; linear_combination hr₀
  rw [hcub, hd]; simp only [map_add, map_mul, map_neg, map_pow]; ring

/-- Kalman observability criterion: if a nonzero eigenvector $u$ of $M$ is annihilated by a linear
functional $l$, then $\det[l; l M; l M^2] = 0$. -/
theorem det_kalman_eq_zero_of_eig_orth {M : M3} {lam : ℝ} {u : Vec3} {l : Fin 3 → ℝ} (hu : u ≠ 0)
    (heig : matAct M u = lam • u) (hl : l 0 * u 0 + l 1 * u 1 + l 2 * u 2 = 0) : (Matrix.of ![l,
    vecMul l M, vecMul (vecMul l M) M]).det = 0 := by
  have hdot (v : Fin 3 → ℝ) (hv : dotProduct v u.ofLp = 0) : dotProduct (vecMul v M) u.ofLp = 0 :=
    by rw [← Matrix.dotProduct_mulVec]; change dotProduct v (matAct M u).ofLp = 0; rw [heig]
       simp [dotProduct, Fin.sum_univ_three] at hv ⊢; linear_combination lam * hv
  have h0 : dotProduct l u.ofLp = 0 := by simpa [dotProduct, Fin.sum_univ_three] using hl
  have h1 := hdot l h0; have h2 := hdot (vecMul l M) h1
  exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨u.ofLp, fun h ↦ hu (by ext i; exact congrFun h i),
    by ext i; fin_cases i <;> assumption⟩

/-- Complex root pair and discriminant dichotomy for a real quadratic $z^2 + p z + q = 0$. -/
theorem quad_complex_roots (p q : ℝ) : ∃ z₁ z₂ : ℂ, z₁ + z₂ = -(p : ℂ) ∧ z₁ * z₂ = (q : ℂ) ∧
    (∀ z : ℂ, z ^ 2 + (p : ℂ) * z + (q : ℂ) = 0 ↔ z = z₁ ∨ z = z₂) ∧ (p ^ 2 - 4 * q < 0 → ‖z₁‖ ^ 2
    = q ∧ ‖z₂‖ ^ 2 = q) ∧ (0 ≤ p ^ 2 - 4 * q → ∃ r₁ r₂ : ℝ, z₁ = r₁ ∧ z₂ = r₂) := by
  have hiff {z₁ z₂ : ℂ} (hs : z₁ + z₂ = -(p : ℂ)) (hp : z₁ * z₂ = (q : ℂ)) (z : ℂ) : z ^ 2 + (p :
      ℂ) * z + (q : ℂ) = 0 ↔ z = z₁ ∨ z = z₂ := by
    rw [show z ^ 2 + (p : ℂ) * z + (q : ℂ) = (z - z₁) * (z - z₂) by linear_combination z * hs - hp,
      mul_eq_zero, sub_eq_zero, sub_eq_zero]
  rcases lt_or_ge (p ^ 2 - 4 * q) 0 with h | h
  · set β := Real.sqrt (q - p ^ 2 / 4); have hβ := Real.sq_sqrt (by linarith : 0 ≤ q - p ^ 2 / 4)
    set z₁ : ℂ := ((-p / 2 : ℝ) : ℂ) + (β : ℂ) * Complex.I
    set z₂ : ℂ := ((-p / 2 : ℝ) : ℂ) - (β : ℂ) * Complex.I
    have hs : z₁ + z₂ = -(p : ℂ) := by dsimp [z₁, z₂]; push_cast; ring
    have hp : z₁ * z₂ = (q : ℂ) := by
      have hβc : (β : ℂ) ^ 2 = (q : ℂ) - (p : ℂ) ^ 2 / 4 := by exact_mod_cast hβ
      rw [show z₁ * z₂ = ((-p / 2 : ℝ) : ℂ) ^ 2 - (β : ℂ) ^ 2 * Complex.I ^ 2 by
        dsimp [z₁, z₂]; ring, Complex.I_sq, hβc]; push_cast; ring
    refine ⟨z₁, z₂, hs, hp, hiff hs hp, fun _ ↦ ⟨?_, ?_⟩, fun h' ↦ absurd h' h.not_ge⟩ <;>
      (rw [Complex.sq_norm, Complex.normSq_apply]; simp [z₁, z₂]; nlinarith [hβ])
  · set s := Real.sqrt (p ^ 2 - 4 * q); set r₁ : ℝ := (-p + s) / 2; set r₂ : ℝ := (-p - s) / 2
    have hsc : (s : ℂ) ^ 2 = (p : ℂ) ^ 2 - 4 * (q : ℂ) := by exact_mod_cast Real.sq_sqrt h
    have hs : (r₁ : ℂ) + (r₂ : ℂ) = -(p : ℂ) := by dsimp [r₁, r₂]; push_cast; ring
    have hp : (r₁ : ℂ) * (r₂ : ℂ) = (q : ℂ) := by
      dsimp [r₁, r₂]; push_cast; linear_combination -hsc / 4
    exact ⟨r₁, r₂, hs, hp, hiff hs hp, fun h' ↦ absurd h' h.not_gt, fun _ ↦ ⟨r₁, r₂, rfl, rfl⟩⟩

/-- Schur-Cohn criterion: both roots of $z^2 + p z + q = 0$ lie inside $|z| < \mu_0$. -/
theorem quadratic_roots_norm_lt_iff {μ₀ p q : ℝ} (hμ₀ : 0 < μ₀) : (∀ z : ℂ, z ^ 2 + (p : ℂ) * z +
    (q : ℂ) = 0 → ‖z‖ < μ₀) ↔ q < μ₀ ^ 2 ∧ |p| * μ₀ < μ₀ ^ 2 + q := by
  obtain ⟨z₁, z₂, hsum, hprod, hiff, hcplx, hreal⟩ := quad_complex_roots p q
  simp_rw [hiff, or_imp, forall_and, forall_eq]
  rcases lt_or_ge (p ^ 2 - 4 * q) 0 with hdisc | hdisc
  · obtain ⟨hn1, hn2⟩ := hcplx hdisc; have hq : 0 < q := by nlinarith [sq_nonneg p]
    have habs : |p| < 2 * Real.sqrt q := by
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (by positivity : 0 ≤ 2 * Real.sqrt q)]
      exact Real.sqrt_lt_sqrt (sq_nonneg p) (by rw [mul_pow, Real.sq_sqrt hq.le]; linarith)
    exact ⟨fun ⟨h1, _⟩ ↦ ⟨by nlinarith [norm_nonneg z₁],
      by nlinarith [sq_nonneg (μ₀ - Real.sqrt q), Real.sq_sqrt hq.le]⟩,
      fun ⟨_, _⟩ ↦ ⟨by nlinarith [norm_nonneg z₁], by nlinarith [norm_nonneg z₂]⟩⟩
  · obtain ⟨r₁, r₂, rfl, rfl⟩ := hreal hdisc
    have hsumR : r₁ + r₂ = -p := by exact_mod_cast hsum
    have hprodR : r₁ * r₂ = q := by exact_mod_cast hprod
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_lt]
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨(le_abs_self q).trans_lt ?_, ?_⟩, fun ⟨hq, hp⟩ ↦ ?_⟩
    · rw [← hprodR, abs_mul]; nlinarith [abs_lt.mpr h1, abs_lt.mpr h2, abs_nonneg r₁, abs_nonneg r₂]
    · rcases le_or_gt 0 p with hp | hp <;> [rw [abs_of_nonneg hp]; rw [abs_of_neg hp]]
      · nlinarith [show 0 < (μ₀ + r₁) * (μ₀ + r₂) by nlinarith]
      · nlinarith [show 0 < (μ₀ - r₁) * (μ₀ - r₂) by nlinarith]
    · have : 0 < (μ₀ + r₁) * (μ₀ + r₂) := by nlinarith [le_abs_self p]
      have : 0 < (μ₀ - r₁) * (μ₀ - r₂) := by nlinarith [neg_le_abs p]
      exact ⟨⟨by by_contra; nlinarith [sq_nonneg (r₁ + μ₀)],
        by by_contra; nlinarith [sq_nonneg (r₁ - μ₀)]⟩,
        ⟨by by_contra; nlinarith [sq_nonneg (r₂ + μ₀)],
        by by_contra; nlinarith [sq_nonneg (r₂ - μ₀)]⟩⟩

end
end Papers.arxiv_2512_24812
