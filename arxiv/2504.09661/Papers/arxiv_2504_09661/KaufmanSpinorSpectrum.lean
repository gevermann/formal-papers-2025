module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oğuz Alp Ağırbaş, Anıl Ata, Eren Demirci,
   Ilmar Gahramanov, Tuğba Hırlı, R. Semih Kanber, Ahmet Berk Kavruk, Mustafa Mullahasanoğlu,
   Zehra Özcan, Cansu Özdemir, Irmak Özgüç, Sinan Ulaş Öztürk, Uveys Turhan, Ali Mert T. Yetkin,
   Yunus Emre Yıldırım, Reyhan Yumuşak, "Ising 100: review of solutions", arXiv:2504.09661 (v1),
   https://arxiv.org/abs/2504.09661. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Defs.Filter
public import Papers.arxiv_2504_09661.KaufmanSpinorOrthog

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Kaufman's Spinor Analysis: Exact Partition Function, Critical Point, and Degeneracy

Formalization of the unconditional spinor-sector diagonalization, Kaufman's exact four-product
2D toroidal Ising partition formula, and the isotropic critical-point and low-temperature
degeneracy analysis of Section 6 (`chapter:6.5`, lines 4337–4346 and 4568–4687) of
"Ising 100: review of solutions" (`arXiv:2504.09661v1`):

1. **Unconditional sector diagonalization and Kaufman's partition formula**:
   `det_kaufmanOrthogParam`, `trace_kaufmanProj_mul_kaufmanV0Spin_pow`, and the unconditional
   identity `torusPartition_eq_kaufman` for all $m \ge 1$, $n \ge 1$, $a \ge 0$, $b > 0$.
2. **Isotropic critical point and degeneracy factor**:
   `cosh_two_mul_dualCoupling_eq_coth`, `cosh_kaufmanGammaAngle_isotropic`,
   `cosh_kaufmanGammaAngle_zero_isotropic`, `kaufmanGammaAngle_zero_eq_zero_iff`,
   `deriv_cosh_dualCoupling_mul_cosh_eq_zero_iff`, `kaufmanDegeneracyEta`,
   `kaufmanDegeneracyEta_def`, `one_lt_kaufmanDegeneracyEta`, `kaufmanDegeneracyEta_lt_two`,
   and `tendsto_kaufmanDegeneracyEta`.

## Source correspondence
- Section 6 (`chapter:6.5`), lines 4337–4346 and 4568–4687 of `arXiv:2504.09661v1`.
-/

public section

namespace Papers.arxiv_2504_09661

open Complex Matrix QuantumInformation

/-! ### 1. Unconditional Sector Diagonalization & Kaufman's Partition Formula -/

private lemma end_one_apply {n : ℕ} (ψ : QubitSpace n) :
    (1 : QubitSpace n →ₗ[ℂ] QubitSpace n) ψ = ψ := rfl

private lemma end_mul_apply {n : ℕ} (A B : QubitSpace n →ₗ[ℂ] QubitSpace n) (ψ : QubitSpace n) :
    (A * B) ψ = A (B ψ) := rfl

private lemma kaufmanDiagSpin_hermitian (n : ℕ) (γ : Fin n → ℝ) (ψ φ : QubitSpace n) :
    inner ℂ (kaufmanDiagSpin n γ ψ) φ = inner ℂ ψ (kaufmanDiagSpin n γ φ) := by
  rw [kaufmanDiagSpin_eq_prod_expPauli]
  have hsite : ∀ (r : Fin n) (θ : ℝ) (v w : QubitSpace n),
      inner ℂ (kaufmanExpPauli (θ : ℂ) (pauliXOp r) v) w =
        inner ℂ v (kaufmanExpPauli (θ : ℂ) (pauliXOp r) w) := by
    intro r θ v w
    rw [kaufmanExpPauli_def, LinearMap.add_apply, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply, end_one_apply,
      end_one_apply, inner_add_left, inner_add_right, inner_smul_left, inner_smul_left,
      inner_smul_right, inner_smul_right, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh,
      Complex.conj_ofReal, Complex.conj_ofReal]
    congr 2
    rw [PiLp.inner_apply, PiLp.inner_apply]
    let eFlip : (Fin n → Bool) ≃ (Fin n → Bool) :=
      { toFun := bitFlip r
        invFun := bitFlip r
        left_inv := bitFlip_bitFlip r
        right_inv := bitFlip_bitFlip r }
    refine Fintype.sum_equiv eFlip _ _ fun x ↦ ?_
    simp [eFlip, pauliXOp_apply]
  have hlist : ∀ l : List (Fin n),
      (∀ v w : QubitSpace n,
        inner ℂ ((l.map fun r ↦ kaufmanExpPauli ((γ r / 2 : ℝ) : ℂ) (pauliXOp r)).prod v) w =
          inner ℂ v
            ((l.reverse.map fun r ↦ kaufmanExpPauli ((γ r / 2 : ℝ) : ℂ) (pauliXOp r)).prod w)) := by
    intro l
    induction l with
    | nil => simp
    | cons r tl ih =>
      intro v w
      simp only [List.map_cons, List.prod_cons, List.reverse_cons, List.map_append,
        List.prod_append, List.map_nil, List.prod_nil, mul_one, end_mul_apply]
      rw [hsite, ih]
  have hcomm : ∀ r s : Fin n,
      Commute (kaufmanExpPauli ((γ r / 2 : ℝ) : ℂ) (pauliXOp r))
        (kaufmanExpPauli ((γ s / 2 : ℝ) : ℂ) (pauliXOp s)) := by
    intro r s
    rw [kaufmanExpPauli_def, kaufmanExpPauli_def]
    exact ((Commute.one_left _).smul_left _ |>.add_left
      ((Commute.one_right _).smul_left _)).smul_right _ |>.add_right
      (((Commute.one_left _).smul_left _ |>.add_left
        ((kaufman_pauliXOp_comm r s).smul_left _)).smul_right _)
  have hrev : ∀ l : List (Fin n),
      (l.reverse.map fun r ↦ kaufmanExpPauli ((γ r / 2 : ℝ) : ℂ) (pauliXOp r)).prod =
        (l.map fun r ↦ kaufmanExpPauli ((γ r / 2 : ℝ) : ℂ) (pauliXOp r)).prod := by
    intro l
    induction l with
    | nil => simp
    | cons r tl ih =>
      simp only [List.reverse_cons, List.map_append, List.prod_append, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil, mul_one, ih]
      refine Commute.list_prod_left _ _ fun A hA ↦ ?_
      rcases List.mem_map.mp hA with ⟨s, _, rfl⟩
      exact (hcomm r s).symm
  rw [List.ofFn_eq_map, hlist, hrev]

private lemma kaufmanPlaneRot_imag_hermitian {n : ℕ} {k l : Fin (2 * n)} (hkl : k ≠ l) (θ : ℝ)
    (ψ φ : QubitSpace n) :
    inner ℂ (kaufmanPlaneRot n k l (2 * (θ : ℂ) * I) ψ) φ =
      inner ℂ ψ (kaufmanPlaneRot n k l (2 * (θ : ℂ) * I) φ) := by
  rw [kaufmanPlaneRot_imag_eq, kaufmanExpPauli_def]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, end_one_apply, inner_add_left,
    inner_add_right, inner_smul_left, inner_smul_right, ← Complex.ofReal_cosh,
    ← Complex.ofReal_sinh, Complex.conj_ofReal, Complex.conj_I]
  congr 2
  rw [end_mul_apply, inner_kaufmanGamma_left, inner_kaufmanGamma_left, ← end_mul_apply,
    kaufmanGamma_mul_of_ne hkl.symm, LinearMap.neg_apply, inner_neg_right, neg_mul_neg]

private lemma kaufmanVaSector_hermitian {n : ℕ} (hn : 1 ≤ n) (pos : Bool) (a : ℝ)
    (ψ φ : QubitSpace n) :
    inner ℂ (kaufmanVaSector n pos a ψ) φ = inner ℂ ψ (kaufmanVaSector n pos a φ) := by
  rw [kaufmanVaSector_of_one_le hn]
  let f : Fin (n - 1) → QubitSpace n →ₗ[ℂ] QubitSpace n := fun r ↦
    kaufmanPlaneRot n ⟨2 * r.val + 1, by omega⟩ ⟨2 * r.val + 2, by omega⟩ (2 * (a : ℂ) * I)
  let B : QubitSpace n →ₗ[ℂ] QubitSpace n :=
    kaufmanPlaneRot n ⟨0, by omega⟩ ⟨2 * n - 1, by omega⟩
      ((if pos then (2 : ℂ) else -2) * (a : ℂ) * I)
  have hB_herm : ∀ v w : QubitSpace n, inner ℂ (B v) w = inner ℂ v (B w) := by
    intro v w; dsimp only [B]
    have h0L : (⟨0, by omega⟩ : Fin (2 * n)) ≠ ⟨2 * n - 1, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp only at this; omega
    cases pos
    · simpa [show (-2 : ℂ) * (a : ℂ) * I = 2 * ((-a : ℝ) : ℂ) * I by push_cast; ring] using
        kaufmanPlaneRot_imag_hermitian h0L (-a) v w
    · simpa using kaufmanPlaneRot_imag_hermitian h0L a v w
  have hf_herm :
      ∀ (r : Fin (n - 1)) (v w : QubitSpace n), inner ℂ (f r v) w = inner ℂ v (f r w) :=
    fun r v w ↦ kaufmanPlaneRot_imag_hermitian
      (fun h ↦ by have := congrArg Fin.val h; dsimp only at this; omega) a v w
  have hcomm_pair : ∀ (i₁ j₁ i₂ j₂ : Fin (2 * n)) (θ₁ θ₂ : ℂ),
      i₁ ≠ i₂ → i₁ ≠ j₂ → j₁ ≠ i₂ → j₁ ≠ j₂ →
      Commute (kaufmanPlaneRot n i₁ j₁ θ₁) (kaufmanPlaneRot n i₂ j₂ θ₂) := by
    intro i₁ j₁ i₂ j₂ θ₁ θ₂ h1 h2 h3 h4
    have hgg : Commute (kaufmanGamma n i₁ * kaufmanGamma n j₁)
        (kaufmanGamma n i₂ * kaufmanGamma n j₂) := by
      rw [Commute, SemiconjBy]
      calc _ = kaufmanGamma n i₁ * (kaufmanGamma n j₁ * kaufmanGamma n i₂) *
            kaufmanGamma n j₂ := by simp [mul_assoc]
        _ = -((kaufmanGamma n i₁ * kaufmanGamma n i₂) *
            (kaufmanGamma n j₁ * kaufmanGamma n j₂)) := by
            rw [kaufmanGamma_mul_of_ne h3]; simp [mul_assoc]
        _ = kaufmanGamma n i₂ * (kaufmanGamma n i₁ *
            (kaufmanGamma n j₁ * kaufmanGamma n j₂)) := by
            rw [kaufmanGamma_mul_of_ne h1]; simp [mul_assoc]
        _ = -(kaufmanGamma n i₂ * ((kaufmanGamma n i₁ * kaufmanGamma n j₂) *
            kaufmanGamma n j₁)) := by rw [kaufmanGamma_mul_of_ne h4]; simp [mul_assoc]
        _ = _ := by rw [kaufmanGamma_mul_of_ne h2]; simp [mul_assoc]
    rw [kaufmanPlaneRot_def, kaufmanPlaneRot_def]
    exact ((Commute.one_left _).smul_left _ |>.add_left
      ((Commute.one_right _).smul_left _)).smul_right _ |>.add_right
      (((Commute.one_left _).smul_left _ |>.add_left (hgg.smul_left _)).smul_right _)
  have hf_comm : ∀ r s : Fin (n - 1), Commute (f r) (f s) := by
    intro r s
    by_cases hrs : r = s
    · subst hrs; exact Commute.refl _
    · have hval : r.val ≠ s.val := fun h ↦ hrs (Fin.ext h)
      refine hcomm_pair _ _ _ _ _ _ ?_ ?_ ?_ ?_ <;>
        (intro h; have := congrArg Fin.val h; dsimp only at this; omega)
  have hf_B : ∀ r : Fin (n - 1), Commute (f r) B := fun r ↦ by
    refine hcomm_pair _ _ _ _ _ _ ?_ ?_ ?_ ?_ <;>
      (intro h; have := congrArg Fin.val h; dsimp only at this; omega)
  have hlist_herm : ∀ l : List (Fin (n - 1)), ∀ v w : QubitSpace n,
      inner ℂ ((l.map f).prod v) w = inner ℂ v ((l.reverse.map f).prod w) := by
    intro l
    induction l with
    | nil => simp
    | cons r tl ih =>
      intro v w
      simp only [List.map_cons, List.prod_cons, List.reverse_cons, List.map_append,
        List.prod_append, List.map_nil, List.prod_nil, mul_one, end_mul_apply]
      rw [hf_herm, ih]
  have hlist_rev : ∀ l : List (Fin (n - 1)), (l.reverse.map f).prod = (l.map f).prod := by
    intro l
    induction l with
    | nil => simp
    | cons r tl ih =>
      simp only [List.reverse_cons, List.map_append, List.prod_append, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil, mul_one, ih]
      refine Commute.list_prod_left _ _ fun A hA ↦ ?_
      rcases List.mem_map.mp hA with ⟨s, _, rfl⟩
      exact (hf_comm r s).symm
  have hcomm_prod : (List.ofFn f).prod * B = B * (List.ofFn f).prod :=
    Commute.list_prod_left _ _ fun A hA ↦ by
      rcases List.mem_ofFn.mp hA with ⟨r, rfl⟩; exact hf_B r
  change inner ℂ (((List.ofFn f).prod * B) ψ) φ = inner ℂ ψ (((List.ofFn f).prod * B) φ)
  rw [end_mul_apply, List.ofFn_eq_map, hlist_herm, hlist_rev, hB_herm, ← end_mul_apply,
    ← List.ofFn_eq_map, ← hcomm_prod]

private lemma kaufmanVaSector_mul_half {n : ℕ} (hn : 1 ≤ n) (pos : Bool) (a : ℝ) :
    kaufmanVaSector n pos (a / 2) * kaufmanVaSector n pos (a / 2) = kaufmanVaSector n pos a := by
  have hcomm_pair : ∀ (i₁ j₁ i₂ j₂ : Fin (2 * n)) (θ₁ θ₂ : ℂ),
      i₁ ≠ i₂ → i₁ ≠ j₂ → j₁ ≠ i₂ → j₁ ≠ j₂ →
      Commute (kaufmanPlaneRot n i₁ j₁ θ₁) (kaufmanPlaneRot n i₂ j₂ θ₂) := by
    intro i₁ j₁ i₂ j₂ θ₁ θ₂ h1 h2 h3 h4
    have hgg : Commute (kaufmanGamma n i₁ * kaufmanGamma n j₁)
        (kaufmanGamma n i₂ * kaufmanGamma n j₂) := by
      rw [Commute, SemiconjBy]
      calc _ = kaufmanGamma n i₁ * (kaufmanGamma n j₁ * kaufmanGamma n i₂) *
            kaufmanGamma n j₂ := by simp [mul_assoc]
        _ = -((kaufmanGamma n i₁ * kaufmanGamma n i₂) *
            (kaufmanGamma n j₁ * kaufmanGamma n j₂)) := by
            rw [kaufmanGamma_mul_of_ne h3]; simp [mul_assoc]
        _ = kaufmanGamma n i₂ * (kaufmanGamma n i₁ *
            (kaufmanGamma n j₁ * kaufmanGamma n j₂)) := by
            rw [kaufmanGamma_mul_of_ne h1]; simp [mul_assoc]
        _ = -(kaufmanGamma n i₂ * ((kaufmanGamma n i₁ * kaufmanGamma n j₂) *
            kaufmanGamma n j₁)) := by rw [kaufmanGamma_mul_of_ne h4]; simp [mul_assoc]
        _ = _ := by rw [kaufmanGamma_mul_of_ne h2]; simp [mul_assoc]
    rw [kaufmanPlaneRot_def, kaufmanPlaneRot_def]
    exact ((Commute.one_left _).smul_left _ |>.add_left
      ((Commute.one_right _).smul_left _)).smul_right _ |>.add_right
      (((Commute.one_left _).smul_left _ |>.add_left (hgg.smul_left _)).smul_right _)
  rw [kaufmanVaSector_of_one_le hn, kaufmanVaSector_of_one_le hn]
  let f : ℝ → Fin (n - 1) → QubitSpace n →ₗ[ℂ] QubitSpace n := fun c r ↦
    kaufmanPlaneRot n ⟨2 * r.val + 1, by omega⟩ ⟨2 * r.val + 2, by omega⟩ (2 * (c : ℂ) * I)
  let B : ℝ → QubitSpace n →ₗ[ℂ] QubitSpace n := fun c ↦
    kaufmanPlaneRot n ⟨0, by omega⟩ ⟨2 * n - 1, by omega⟩
      ((if pos then (2 : ℂ) else -2) * (c : ℂ) * I)
  have hfB : ∀ c₁ c₂ r, Commute (f c₁ r) (B c₂) := fun c₁ c₂ r ↦
    hcomm_pair _ _ _ _ _ _ (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)
      (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)
      (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)
      (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)
  have hff : ∀ c₁ c₂ (r s : Fin (n - 1)), r ≠ s → Commute (f c₁ r) (f c₂ s) :=
    fun c₁ c₂ r s hrs ↦
      have hval : r.val ≠ s.val := fun h ↦ hrs (Fin.ext h)
      hcomm_pair _ _ _ _ _ _ (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)
        (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)
        (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)
        (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)
  have hBmul : B (a / 2) * B (a / 2) = B a := by
    dsimp only [B]
    rw [kaufmanPlaneRot_mul_add
      (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)]
    congr 1; cases pos <;> (simp; ring)
  have hfmul : ∀ l : List (Fin (n - 1)), l.Nodup →
      (l.map (f (a / 2))).prod * (l.map (f (a / 2))).prod = (l.map (f a)).prod := by
    intro l
    induction l with
    | nil => simp
    | cons r tl ih =>
      intro hnd
      rw [List.nodup_cons] at hnd
      simp only [List.map_cons, List.prod_cons]
      have hcomm_tl : Commute (f (a / 2) r) (tl.map (f (a / 2))).prod :=
        Commute.list_prod_right _ _ fun A hA ↦ by
          rcases List.mem_map.mp hA with ⟨s, hs, rfl⟩
          exact hff _ _ r s fun h ↦ hnd.1 (h ▸ hs)
      calc f (a / 2) r * (tl.map (f (a / 2))).prod *
            (f (a / 2) r * (tl.map (f (a / 2))).prod) =
            (f (a / 2) r * f (a / 2) r) *
              ((tl.map (f (a / 2))).prod * (tl.map (f (a / 2))).prod) := by
              rw [mul_assoc, ← mul_assoc (tl.map (f (a / 2))).prod, ← hcomm_tl.eq, mul_assoc,
                ← mul_assoc (f (a / 2) r)]
        _ = f a r * (tl.map (f a)).prod := by
            rw [ih hnd.2]; congr 1
            dsimp only [f]
            rw [kaufmanPlaneRot_mul_add
              (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)]
            congr 1; push_cast; ring
  have hcomm_prod : Commute (List.ofFn (f (a / 2))).prod (B (a / 2)) :=
    Commute.list_prod_left _ _ fun A hA ↦ by
      rcases List.mem_ofFn.mp hA with ⟨r, rfl⟩; exact hfB _ _ r
  change ((List.ofFn (f (a / 2))).prod * B (a / 2)) *
    ((List.ofFn (f (a / 2))).prod * B (a / 2)) = (List.ofFn (f a)).prod * B a
  calc ((List.ofFn (f (a / 2))).prod * B (a / 2)) *
        ((List.ofFn (f (a / 2))).prod * B (a / 2)) =
      ((List.ofFn (f (a / 2))).prod * (List.ofFn (f (a / 2))).prod) *
        (B (a / 2) * B (a / 2)) := by
        rw [mul_assoc, ← mul_assoc (B (a / 2)), ← hcomm_prod.eq, mul_assoc,
          ← mul_assoc (List.ofFn (f (a / 2))).prod]
    _ = (List.ofFn (f a)).prod * B a := by
        rw [hBmul, List.ofFn_eq_map, List.ofFn_eq_map,
          hfmul (List.finRange _) (List.nodup_finRange _)]

private lemma exists_alt_conj_v0Spin {n : ℕ} (hn : 1 ≤ n) (pos : Bool) (a bDual : ℝ) :
    ∃ W W_inv : QubitSpace n →ₗ[ℂ] QubitSpace n,
      W * W_inv = 1 ∧ W_inv * W = 1 ∧
      W_inv * kaufmanV0Spin n pos a bDual * W = kaufmanV0Spin n pos (-a) (-bDual) := by
  let l : List (Fin (2 * n)) := (List.finRange n).map fun r : Fin n ↦ ⟨2 * r.val, by omega⟩
  let W : QubitSpace n →ₗ[ℂ] QubitSpace n := (l.map (kaufmanGamma n)).prod
  let W_inv : QubitSpace n →ₗ[ℂ] QubitSpace n := (l.reverse.map (kaufmanGamma n)).prod
  have hmul1 : ∀ xs : List (Fin (2 * n)),
      (xs.map (kaufmanGamma n)).prod * (xs.reverse.map (kaufmanGamma n)).prod = 1 := by
    intro xs
    induction xs with
    | nil => simp
    | cons i tl ih =>
      simp only [List.map_cons, List.prod_cons, List.reverse_cons, List.map_append,
        List.prod_append, List.map_nil, List.prod_nil, mul_one]
      calc kaufmanGamma n i * (tl.map (kaufmanGamma n)).prod *
            ((tl.reverse.map (kaufmanGamma n)).prod * kaufmanGamma n i) =
          kaufmanGamma n i * ((tl.map (kaufmanGamma n)).prod *
            (tl.reverse.map (kaufmanGamma n)).prod) * kaufmanGamma n i := by simp [mul_assoc]
        _ = 1 := by rw [ih, mul_one, kaufmanGamma_mul_self]
  have hmul2 : ∀ xs : List (Fin (2 * n)),
      (xs.reverse.map (kaufmanGamma n)).prod * (xs.map (kaufmanGamma n)).prod = 1 := by
    intro xs
    simpa using hmul1 xs.reverse
  have hconj_gamma : ∀ (xs : List (Fin (2 * n))) (k : Fin (2 * n)), xs.Nodup →
      (xs.reverse.map (kaufmanGamma n)).prod * kaufmanGamma n k *
        (xs.map (kaufmanGamma n)).prod =
        ((-1 : ℂ) ^ (if k ∈ xs then xs.length - 1 else xs.length)) • kaufmanGamma n k := by
    intro xs
    induction xs with
    | nil => simp
    | cons i tl ih =>
      intro k hnd
      rw [List.nodup_cons] at hnd
      simp only [List.reverse_cons, List.map_append, List.prod_append, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil, mul_one, List.mem_cons, List.length_cons]
      have hstep :
          (tl.reverse.map (kaufmanGamma n)).prod * kaufmanGamma n i * kaufmanGamma n k *
            (kaufmanGamma n i * (tl.map (kaufmanGamma n)).prod) =
          (tl.reverse.map (kaufmanGamma n)).prod *
            (kaufmanGamma n i * kaufmanGamma n k * kaufmanGamma n i) *
            (tl.map (kaufmanGamma n)).prod := by simp [mul_assoc]
      rw [hstep]
      by_cases hki : k = i
      · subst hki
        have hnot : k ∉ tl := hnd.1
        rw [kaufmanGamma_mul_self, one_mul, ih k hnd.2]
        simp [hnot]
      · have hanti : kaufmanGamma n i * kaufmanGamma n k * kaufmanGamma n i =
            -(kaufmanGamma n k) := by
          rw [kaufmanGamma_mul_of_ne (Ne.symm hki), neg_mul, mul_assoc, kaufmanGamma_mul_self,
            mul_one]
        rw [hanti, mul_neg, neg_mul, ih k hnd.2]
        by_cases hktl : k ∈ tl
        · have hpos : 1 ≤ tl.length := List.length_pos_of_mem hktl
          simp only [hki, hktl, false_or, ↓reduceIte, Nat.add_sub_cancel, ← neg_smul]
          congr 1
          have hpow : (-1 : ℂ) ^ tl.length = -((-1 : ℂ) ^ (tl.length - 1)) := by
            conv_lhs => rw [show tl.length = (tl.length - 1) + 1 by omega, pow_succ]
            ring
          exact hpow.symm
        · simp only [hki, hktl, or_self, ↓reduceIte, ← neg_smul, pow_succ]; congr 1; ring
  have hl_nd : l.Nodup :=
    (List.nodup_finRange n).map fun r s h ↦
      Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)
  have hl_len : l.length = n := by simp [l]
  have hconj_even_odd : ∀ (k₁ k₂ : Fin (2 * n)),
      (k₁.val % 2 = 0 ∧ k₂.val % 2 = 1) ∨ (k₁.val % 2 = 1 ∧ k₂.val % 2 = 0) →
      W_inv * (kaufmanGamma n k₁ * kaufmanGamma n k₂) * W =
        -(kaufmanGamma n k₁ * kaufmanGamma n k₂) := by
    intro k₁ k₂ hpar
    have hmem : ∀ k : Fin (2 * n), k ∈ l ↔ k.val % 2 = 0 := fun k ↦ by
      simp only [l, List.mem_map, List.mem_finRange, true_and]
      constructor
      · rintro ⟨r, rfl⟩; dsimp only; omega
      · intro hm; exact ⟨⟨k.val / 2, by omega⟩, Fin.ext (by dsimp only; omega)⟩
    have hc1 := hconj_gamma l k₁ hl_nd
    have hc2 := hconj_gamma l k₂ hl_nd
    have hsplit : W_inv * (kaufmanGamma n k₁ * kaufmanGamma n k₂) * W =
        (W_inv * kaufmanGamma n k₁ * W) * (W_inv * kaufmanGamma n k₂ * W) := by
      calc W_inv * (kaufmanGamma n k₁ * kaufmanGamma n k₂) * W =
            W_inv * kaufmanGamma n k₁ * 1 * kaufmanGamma n k₂ * W := by simp [mul_assoc]
        _ = W_inv * kaufmanGamma n k₁ * (W * W_inv) * kaufmanGamma n k₂ * W := by rw [hmul1]
        _ = _ := by simp [mul_assoc]
    rw [hsplit]
    change
      ((l.reverse.map (kaufmanGamma n)).prod * kaufmanGamma n k₁ *
        (l.map (kaufmanGamma n)).prod) *
      ((l.reverse.map (kaufmanGamma n)).prod * kaufmanGamma n k₂ *
        (l.map (kaufmanGamma n)).prod) = _
    rw [hc1, hc2, smul_mul_smul_comm, hl_len]
    have hsgn : ((-1 : ℂ) ^ (if k₁ ∈ l then n - 1 else n)) *
        ((-1 : ℂ) ^ (if k₂ ∈ l then n - 1 else n)) = -1 := by
      rcases hpar with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hm1 : k₁ ∈ l := (hmem k₁).mpr h1
        have hm2 : k₂ ∉ l := fun h ↦ by have := (hmem k₂).mp h; omega
        simp only [hm1, hm2, ↓reduceIte, ← pow_add]
        rw [show (n - 1) + n = 2 * (n - 1) + 1 by omega]
        exact (odd_two_mul_add_one (n - 1)).neg_one_pow
      · have hm1 : k₁ ∉ l := fun h ↦ by have := (hmem k₁).mp h; omega
        have hm2 : k₂ ∈ l := (hmem k₂).mpr h2
        simp only [hm1, hm2, ↓reduceIte, ← pow_add]
        rw [show n + (n - 1) = 2 * (n - 1) + 1 by omega]
        exact (odd_two_mul_add_one (n - 1)).neg_one_pow
    rw [hsgn, neg_one_smul]
  have hconj_rot : ∀ (k₁ k₂ : Fin (2 * n)) (θ : ℂ),
      (k₁.val % 2 = 0 ∧ k₂.val % 2 = 1) ∨ (k₁.val % 2 = 1 ∧ k₂.val % 2 = 0) →
      W_inv * kaufmanPlaneRot n k₁ k₂ θ * W = kaufmanPlaneRot n k₁ k₂ (-θ) := by
    intro k₁ k₂ θ hpar
    rw [kaufmanPlaneRot_def, kaufmanPlaneRot_def, neg_div, Complex.cos_neg, Complex.sin_neg,
      mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_one,
      hmul2, hconj_even_odd k₁ k₂ hpar, smul_neg, neg_smul]
  have hconj_prod : ∀ xs : List (QubitSpace n →ₗ[ℂ] QubitSpace n),
      W_inv * xs.prod * W = (xs.map fun A ↦ W_inv * A * W).prod := by
    intro xs
    induction xs with
    | nil => simp only [List.prod_nil, List.map_nil, mul_one]; exact hmul2 l
    | cons A tl ih =>
      simp only [List.prod_cons, List.map_cons, ← ih]
      calc W_inv * (A * tl.prod) * W = W_inv * A * 1 * tl.prod * W := by simp [mul_assoc]
        _ = W_inv * A * (W * W_inv) * tl.prod * W := by rw [hmul1]
        _ = _ := by simp [mul_assoc]
  have hconj_vb : ∀ c : ℝ, W_inv * kaufmanVbHalf n c * W = kaufmanVbHalf n (-c) := fun c ↦ by
    rw [kaufmanVbHalf_def, kaufmanVbHalf_def, kaufmanDiagSpin_def, kaufmanDiagSpin_def,
      hconj_prod, List.map_ofFn]
    refine congrArg List.prod (congrArg List.ofFn (funext fun r ↦ ?_))
    dsimp only [Function.comp_def]
    have hpar : ((⟨2 * r.val, by omega⟩ : Fin (2 * n)).val % 2 = 0 ∧
        (⟨2 * r.val + 1, by omega⟩ : Fin (2 * n)).val % 2 = 1) := ⟨by dsimp; omega, by dsimp; omega⟩
    rw [hconj_rot _ _ _ (Or.inl hpar)]
    congr 1; push_cast; ring
  have hconj_va : W_inv * kaufmanVaSector n pos a * W = kaufmanVaSector n pos (-a) := by
    rw [kaufmanVaSector_of_one_le hn, kaufmanVaSector_of_one_le hn]
    set P := (List.ofFn fun r : Fin (n - 1) ↦
      kaufmanPlaneRot n ⟨2 * r.val + 1, by omega⟩ ⟨2 * r.val + 2, by omega⟩
        (2 * (a : ℂ) * I)).prod
    set Q := kaufmanPlaneRot n ⟨0, by omega⟩ ⟨2 * n - 1, by omega⟩
      ((if pos then (2 : ℂ) else -2) * (a : ℂ) * I)
    have hW_split : W_inv * (P * Q) * W = (W_inv * P * W) * (W_inv * Q * W) := by
      calc W_inv * (P * Q) * W = W_inv * P * 1 * Q * W := by simp [mul_assoc]
        _ = W_inv * P * (W * W_inv) * Q * W := by rw [hmul1]
        _ = _ := by simp [mul_assoc]
    rw [hW_split]
    congr 1
    · dsimp only [P]
      rw [hconj_prod, List.map_ofFn]
      refine congrArg List.prod (congrArg List.ofFn (funext fun r ↦ ?_))
      dsimp only [Function.comp_def]
      have hpar : ((⟨2 * r.val + 1, by omega⟩ : Fin (2 * n)).val % 2 = 1 ∧
          (⟨2 * r.val + 2, by omega⟩ : Fin (2 * n)).val % 2 = 0) :=
        ⟨by dsimp; omega, by dsimp; omega⟩
      rw [hconj_rot _ _ _ (Or.inr hpar)]
      congr 1; push_cast; ring
    · dsimp only [Q]
      have hpar : ((⟨0, by omega⟩ : Fin (2 * n)).val % 2 = 0 ∧
          (⟨2 * n - 1, by omega⟩ : Fin (2 * n)).val % 2 = 1) := ⟨by simp, by dsimp; omega⟩
      rw [hconj_rot _ _ _ (Or.inl hpar)]
      cases pos
      · simp [mul_neg]
      · simp
  refine ⟨W, W_inv, hmul1 l, hmul2 l, ?_⟩
  rw [kaufmanV0Spin_def, kaufmanV0Spin_def]
  calc W_inv * (kaufmanVbHalf n bDual * kaufmanVaSector n pos a * kaufmanVbHalf n bDual) * W =
        (W_inv * kaufmanVbHalf n bDual * W) * (W_inv * kaufmanVaSector n pos a * W) *
          (W_inv * kaufmanVbHalf n bDual * W) := by
          calc _ = W_inv * kaufmanVbHalf n bDual * 1 * kaufmanVaSector n pos a * 1 *
                kaufmanVbHalf n bDual * W := by simp [mul_assoc]
            _ = W_inv * kaufmanVbHalf n bDual * (W * W_inv) * kaufmanVaSector n pos a *
                (W * W_inv) * kaufmanVbHalf n bDual * W := by rw [hmul1]
            _ = _ := by simp [mul_assoc]
    _ = _ := by rw [hconj_vb, hconj_va]

private lemma spinLift_v0Spin_eq_diagSpin {n : ℕ} (hn : 1 ≤ n) (pos : Bool) {a bDual : ℝ}
    (ha : 0 ≤ a) (hbDual : 0 < bDual) :
    let T := kaufmanOrthogParam n pos (fun t ↦ kaufmanDelta a bDual (kaufmanModeFreq n pos t))
    ∃ U U_inv : QubitSpace n →ₗ[ℂ] QubitSpace n,
      U * U_inv = 1 ∧ U_inv * U = 1 ∧
      U * kaufmanV0Spin n pos a bDual * U_inv =
        kaufmanDiagSpin n (kaufmanSectorGamma n pos a bDual) ∧
      U * kaufmanParity n * U_inv = (T.det : ℂ) • kaufmanParity n := by
  intro T
  set γ : Fin n → ℝ := kaufmanSectorGamma n pos a bDual
  have hTT : T * Tᵀ = 1 := kaufmanOrthogParam_mul_transpose hn pos _
  have hTTt : Tᵀ * T = 1 := mul_eq_one_comm.mp hTT
  rcases exists_unitary_kaufmanSpinLift T hTT with ⟨U, U_inv, hliftU, hunitU, hparU⟩
  have hdet_sq : T.det * T.det = 1 := by
    have h := congrArg Matrix.det hTT
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h; exact h
  have hparU' : U * kaufmanParity n * U_inv = (T.det : ℂ) • kaufmanParity n := by
    have hdetC : (T.det : ℂ) * (T.det : ℂ) = 1 := by exact_mod_cast hdet_sq
    calc U * kaufmanParity n * U_inv =
          U * ((T.det : ℂ) • ((T.det : ℂ) • kaufmanParity n)) * U_inv := by
            rw [smul_smul, hdetC, one_smul]
      _ = (T.det : ℂ) • (U * (U_inv * kaufmanParity n * U) * U_inv) := by
            rw [← hparU, mul_smul_comm, smul_mul_assoc]
      _ = (T.det : ℂ) • kaufmanParity n := by
            rw [show U * (U_inv * kaufmanParity n * U) * U_inv =
              (U * U_inv) * kaufmanParity n * (U * U_inv) by simp [mul_assoc],
              hliftU.1, one_mul, mul_one]
  have hliftUinv : IsKaufmanSpinLift n ((Tᵀ).map Complex.ofReal) U_inv U := by
    refine ⟨hliftU.2.1, hliftU.1, fun k ↦ ?_⟩
    have hsum : ∑ l : Fin (2 * n), (T l k : ℂ) • (U_inv * kaufmanGamma n l * U) =
        kaufmanGamma n k := by
      simp_rw [hliftU.2.2]
      change ∑ l : Fin (2 * n), (T l k : ℂ) •
        (∑ j : Fin (2 * n), (T l j : ℂ) • kaufmanGamma n j) = kaufmanGamma n k
      simp_rw [Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      have hinner : ∀ j : Fin (2 * n),
          (∑ l : Fin (2 * n), ((T l k : ℂ) * (T l j : ℂ)) • kaufmanGamma n j) =
            (if k = j then (1 : ℂ) else 0) • kaufmanGamma n j := fun j ↦ by
        rw [← Finset.sum_smul]
        have hkj : (Tᵀ * T) k j = (1 : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) k j := by rw [hTTt]
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at hkj
        have hkjC : (∑ l : Fin (2 * n), (T l k : ℂ) * (T l j : ℂ)) =
            if k = j then 1 else 0 := by
          have hC := congrArg Complex.ofReal hkj
          rw [Complex.ofReal_sum] at hC
          simp only [Complex.ofReal_mul] at hC
          rw [hC]; split_ifs <;> simp
        rw [hkjC]
      simp_rw [hinner]; simp
    calc U * kaufmanGamma n k * U_inv =
          U * (∑ l : Fin (2 * n), (T l k : ℂ) • (U_inv * kaufmanGamma n l * U)) * U_inv := by
            rw [hsum]
      _ = ∑ l : Fin (2 * n), (T l k : ℂ) • kaufmanGamma n l := by
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [mul_smul_comm, smul_mul_assoc,
              show U * (U_inv * kaufmanGamma n l * U) * U_inv =
                (U * U_inv) * kaufmanGamma n l * (U * U_inv) by simp [mul_assoc],
              hliftU.1, one_mul, mul_one]
  have hlift_comb : IsKaufmanSpinLift n (kaufmanDiagRot n γ)
      (U * kaufmanV0Spin n pos a bDual * U_inv)
      (U * kaufmanV0Spin n pos (-a) (-bDual) * U_inv) := by
    have hcomb := (hliftU.mul (isKaufmanSpinLift_kaufmanV0Spin hn pos a bDual)).mul hliftUinv
    rw [kaufmanOrthogParam_conj_v0Rot hn pos ha hbDual] at hcomb
    simpa only [mul_assoc] using hcomb
  rcases hlift_comb.eq_smul (isKaufmanSpinLift_kaufmanDiagSpin n γ) with ⟨c, hc_ne0, hc_raw⟩
  have hc : U * kaufmanV0Spin n pos a bDual * U_inv = c⁻¹ • kaufmanDiagSpin n γ := by
    have h := congrArg (c⁻¹ • ·) hc_raw
    rw [smul_smul, inv_mul_cancel₀ hc_ne0, one_smul] at h
    exact h.symm
  have hc_ne : c⁻¹ ≠ 0 := inv_ne_zero hc_ne0
  have hc_pos : ∃ r : ℝ, 0 < r ∧ c⁻¹ = (r : ℂ) := by
    let ψ₀ : QubitSpace n := ket (fun _ ↦ false)
    have hψ₀ : ψ₀ ≠ 0 := by
      intro h0
      have hx := congrArg (fun v ↦ v.ofLp (fun _ ↦ false)) h0
      simp [ψ₀, ket_apply] at hx
    let D := kaufmanDiagSpin n (fun r ↦ γ r / 2)
    have hDD : D * D = kaufmanDiagSpin n γ := by
      dsimp only [D]; rw [kaufmanDiagSpin_mul_add]; congr 1; ext r; ring
    have hD_inv : kaufmanDiagSpin n (fun r ↦ -(γ r / 2)) * D = 1 := by
      dsimp only [D]; rw [kaufmanDiagSpin_mul_add]
      simp [kaufmanDiagSpin_zero]
    have hDψ : D ψ₀ ≠ 0 := fun h0 ↦ hψ₀ <| by
      have := congrArg (kaufmanDiagSpin n fun r ↦ -(γ r / 2)) h0
      rw [map_zero, ← end_mul_apply, hD_inv, end_one_apply] at this; exact this
    have hR_pos : inner ℂ ψ₀ (kaufmanDiagSpin n γ ψ₀) = ((‖D ψ₀‖ ^ 2 : ℝ) : ℂ) := by
      rw [← hDD, end_mul_apply, ← kaufmanDiagSpin_hermitian, inner_self_eq_norm_sq_to_K]
      simp [D]
    let φ₀ : QubitSpace n := U_inv ψ₀
    let χ₀ : QubitSpace n := kaufmanVaSector n pos (a / 2) (kaufmanVbHalf n bDual φ₀)
    have hχ₀ : χ₀ ≠ 0 := by
      intro h0
      have hva_inv := (isKaufmanSpinLift_kaufmanVaSector hn pos (a / 2)).2.1
      have h1 := congrArg (kaufmanVaSector n pos (-(a / 2))) h0
      rw [map_zero, ← end_mul_apply, hva_inv, end_one_apply] at h1
      have hvb_inv := (isKaufmanSpinLift_kaufmanDiagSpin n (fun _ ↦ bDual)).2.1
      have h2 := congrArg (kaufmanDiagSpin n fun _ ↦ -bDual) h1
      rw [kaufmanVbHalf_def] at h2
      rw [map_zero, ← end_mul_apply, hvb_inv, end_one_apply] at h2
      have h3 := congrArg U h2
      rw [map_zero, ← end_mul_apply, hliftU.1, end_one_apply] at h3
      exact hψ₀ h3
    have hL_pos : inner ℂ ψ₀ ((U * kaufmanV0Spin n pos a bDual * U_inv) ψ₀) =
        ((‖χ₀‖ ^ 2 : ℝ) : ℂ) := by
      have hunitU' : ∀ v w : QubitSpace n, inner ℂ v (U w) = inner ℂ (U_inv v) w := by
        intro v w
        rw [← inner_conj_symm, hunitU, inner_conj_symm]
      calc inner ℂ ψ₀ ((U * kaufmanV0Spin n pos a bDual * U_inv) ψ₀) =
            inner ℂ φ₀ (kaufmanV0Spin n pos a bDual φ₀) := by
              rw [mul_assoc, end_mul_apply, hunitU', end_mul_apply]
        _ = inner ℂ (kaufmanVbHalf n bDual φ₀)
              (kaufmanVaSector n pos a (kaufmanVbHalf n bDual φ₀)) := by
              rw [kaufmanV0Spin_def, end_mul_apply, end_mul_apply, kaufmanVbHalf_def,
                ← kaufmanDiagSpin_hermitian]
        _ = inner ℂ χ₀ χ₀ := by
              rw [← kaufmanVaSector_mul_half hn pos a, end_mul_apply,
                ← kaufmanVaSector_hermitian hn pos (a / 2)]
        _ = ((‖χ₀‖ ^ 2 : ℝ) : ℂ) := by rw [inner_self_eq_norm_sq_to_K]; simp
    have hinner_eq := congrArg (fun M : QubitSpace n →ₗ[ℂ] QubitSpace n ↦ inner ℂ ψ₀ (M ψ₀)) hc
    rw [hL_pos, LinearMap.smul_apply, inner_smul_right, hR_pos] at hinner_eq
    have hden_pos : (0 : ℝ) < ‖D ψ₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hDψ)
    have hnum_pos : (0 : ℝ) < ‖χ₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hχ₀)
    have hdenC : ((‖D ψ₀‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hden_pos.ne'
    refine ⟨‖χ₀‖ ^ 2 / ‖D ψ₀‖ ^ 2, div_pos hnum_pos hden_pos, ?_⟩
    rw [Complex.ofReal_div]
    exact (eq_div_iff hdenC).mpr hinner_eq.symm
  have hc_inv : U * kaufmanV0Spin n pos (-a) (-bDual) * U_inv =
      (c⁻¹)⁻¹ • kaufmanDiagSpin n (fun r ↦ -γ r) := by
    have hprod :
      (c⁻¹ • kaufmanDiagSpin n γ) * (U * kaufmanV0Spin n pos (-a) (-bDual) * U_inv) = 1 := by
      rw [← hc]; exact hlift_comb.1
    calc U * kaufmanV0Spin n pos (-a) (-bDual) * U_inv =
          ((c⁻¹)⁻¹ • kaufmanDiagSpin n (fun r ↦ -γ r)) *
            ((c⁻¹ • kaufmanDiagSpin n γ) *
              (U * kaufmanV0Spin n pos (-a) (-bDual) * U_inv)) := by
            rw [← mul_assoc, smul_mul_smul_comm, inv_mul_cancel₀ hc_ne, one_smul,
              show kaufmanDiagSpin n (fun r ↦ -γ r) * kaufmanDiagSpin n γ = 1 by
                simpa using kaufmanDiagSpin_mul_neg n (fun r ↦ -γ r), one_mul]
      _ = (c⁻¹)⁻¹ • kaufmanDiagSpin n (fun r ↦ -γ r) := by rw [hprod, mul_one]
  have htr_pos : LinearMap.trace ℂ (QubitSpace n) (kaufmanDiagSpin n γ) =
      ∏ r : Fin n, (2 * Real.cosh (γ r / 2) : ℂ) := by
    have h := trace_parityLinear_mul_kaufmanDiagSpin_pow 1 n 0 γ
    simp only [zero_smul, add_zero, pow_one, smul_mul_assoc, one_mul, map_smul, smul_eq_mul,
      zero_mul, Nat.cast_one, one_div] at h
    have h2 : (2⁻¹ : ℂ) ≠ 0 := by norm_num
    have hres := mul_left_cancel₀ h2 h
    simpa [div_eq_mul_inv, mul_comm] using hres
  have htr_neg : LinearMap.trace ℂ (QubitSpace n) (kaufmanDiagSpin n fun r ↦ -γ r) =
      ∏ r : Fin n, (2 * Real.cosh (γ r / 2) : ℂ) := by
    have h := trace_parityLinear_mul_kaufmanDiagSpin_pow 1 n 0 (fun r ↦ -γ r)
    simp only [zero_smul, add_zero, pow_one, smul_mul_assoc, one_mul, map_smul, smul_eq_mul,
      zero_mul, Nat.cast_one, one_div] at h
    have h2 : (2⁻¹ : ℂ) ≠ 0 := by norm_num
    have hres := mul_left_cancel₀ h2 h
    rw [hres]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    rw [show (2 : ℝ)⁻¹ * -γ r = -(γ r / 2) by ring, Real.cosh_neg]
  have htr_eq : LinearMap.trace ℂ (QubitSpace n) (kaufmanV0Spin n pos a bDual) =
      LinearMap.trace ℂ (QubitSpace n) (kaufmanV0Spin n pos (-a) (-bDual)) := by
    rcases exists_alt_conj_v0Spin hn pos a bDual with ⟨W, W_inv, hW1, _, hWconj⟩
    rw [← hWconj, LinearMap.trace_mul_comm, ← mul_assoc, hW1, one_mul]
  have htr_L : LinearMap.trace ℂ (QubitSpace n) (U * kaufmanV0Spin n pos a bDual * U_inv) =
      LinearMap.trace ℂ (QubitSpace n) (kaufmanV0Spin n pos a bDual) := by
    rw [LinearMap.trace_mul_comm, ← mul_assoc, hliftU.2.1, one_mul]
  have htr_R : LinearMap.trace ℂ (QubitSpace n) (U * kaufmanV0Spin n pos (-a) (-bDual) * U_inv) =
      LinearMap.trace ℂ (QubitSpace n) (kaufmanV0Spin n pos (-a) (-bDual)) := by
    rw [LinearMap.trace_mul_comm, ← mul_assoc, hliftU.2.1, one_mul]
  have htr_ne : (∏ r : Fin n, (2 * Real.cosh (γ r / 2) : ℂ)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro r _
    have hp : (0 : ℝ) < 2 * Real.cosh (γ r / 2) := by linarith [Real.cosh_pos (γ r / 2)]
    exact_mod_cast hp.ne'
  have hc_sq : c⁻¹ = (c⁻¹)⁻¹ := by
    have h1 : c⁻¹ * ∏ r : Fin n, (2 * Real.cosh (γ r / 2) : ℂ) =
        (c⁻¹)⁻¹ * ∏ r : Fin n, (2 * Real.cosh (γ r / 2) : ℂ) := by
      calc c⁻¹ * ∏ r : Fin n, (2 * Real.cosh (γ r / 2) : ℂ) =
            LinearMap.trace ℂ (QubitSpace n) (c⁻¹ • kaufmanDiagSpin n γ) := by
              rw [map_smul, smul_eq_mul, htr_pos]
        _ = LinearMap.trace ℂ (QubitSpace n) (kaufmanV0Spin n pos a bDual) := by rw [← hc, htr_L]
        _ = LinearMap.trace ℂ (QubitSpace n) (kaufmanV0Spin n pos (-a) (-bDual)) := htr_eq
        _ = LinearMap.trace ℂ (QubitSpace n) ((c⁻¹)⁻¹ • kaufmanDiagSpin n fun r ↦ -γ r) := by
              rw [← htr_R, hc_inv]
        _ = (c⁻¹)⁻¹ * ∏ r : Fin n, (2 * Real.cosh (γ r / 2) : ℂ) := by
              rw [map_smul, smul_eq_mul, htr_neg]
    exact mul_right_cancel₀ htr_ne h1
  have hc1 : c⁻¹ = 1 := by
    rcases hc_pos with ⟨r, hr, hcr⟩
    rw [hcr] at hc_sq ⊢
    have hr2 : r * r = 1 := by
      have hC : (r : ℂ) * (r : ℂ) = 1 := by
        calc (r : ℂ) * (r : ℂ) = (r : ℂ) * (r : ℂ)⁻¹ := by rw [← hc_sq]
          _ = 1 := mul_inv_cancel₀ (by exact_mod_cast hr.ne')
      exact_mod_cast hC
    have hr1 : r = 1 := by nlinarith
    simp [hr1]
  rw [hc1, one_smul] at hc
  exact ⟨U, U_inv, hliftU.1, hliftU.2.1, hc, hparU'⟩

/-- **Exact determinant sign of the real standing-wave matrix**: $\det T^+(\theta) = +1$ in the
odd (antiperiodic) sector and $\det T^-(\theta) = -1$ in the even (periodic) sector, for every
$n \ge 1$ and every real angle vector $\theta$. -/
theorem det_kaufmanOrthogParam {n : ℕ} (hn : 1 ≤ n) (pos : Bool) (θ : Fin n → ℝ) :
    (kaufmanOrthogParam n pos θ).det = if pos then 1 else -1 := by
  let θ₀ : Fin n → ℝ := fun t ↦ kaufmanDelta 0 1 (kaufmanModeFreq n pos t)
  have hdet_const : (kaufmanOrthogParam n pos θ).det = (kaufmanOrthogParam n pos θ₀).det := by
    let path : ℝ → Fin n → ℝ := fun t r ↦ (1 - t) * θ₀ r + t * θ r
    let f : ℝ → ℝ := fun t ↦ (kaufmanOrthogParam n pos (path t)).det
    have hentry_cont : ∀ i j : Fin (2 * n),
        Continuous (fun t : ℝ ↦ kaufmanOrthogParam n pos (path t) i j) := by
      intro i j
      simp only [kaufmanOrthogParam_apply]
      by_cases hi : i.val / 2 < n
      · simp only [hi, ↓reduceDIte]
        let r : Fin n := ⟨i.val / 2, hi⟩
        have hang_cont : Continuous (fun t : ℝ ↦ kaufmanModeAngle n pos (path t) r) := by
          simp only [kaufmanModeAngle_def]
          cases pos <;> dsimp only [path] <;> split_ifs <;> fun_prop
        have hpsi_cont : Continuous (fun t : ℝ ↦
            kaufmanBlochVec n (kaufmanModeFreq n pos r)
              (kaufmanUkUpVec (kaufmanModeAngle n pos (path t) r)) j) := by
          simp only [kaufmanBlochVec_def]
          refine Continuous.mul continuous_const ?_
          have hidx2 : (⟨j.val % 2, Nat.mod_lt _ two_pos⟩ : Fin 2) = 0 ∨
              (⟨j.val % 2, Nat.mod_lt _ two_pos⟩ : Fin 2) = 1 := by
            match (⟨j.val % 2, Nat.mod_lt _ two_pos⟩ : Fin 2) with
            | ⟨0, _⟩ => exact Or.inl rfl
            | ⟨1, _⟩ => exact Or.inr rfl
          rcases hidx2 with h0 | h1
          · rw [h0]; simp only [kaufmanUkUpVec_def, Matrix.cons_val_zero]; fun_prop
          · rw [h1]; simp only [kaufmanUkUpVec_def, Matrix.cons_val_one, Matrix.cons_val_fin_one]
            fun_prop
        split_ifs <;> fun_prop
      · simp only [hi, ↓reduceDIte]; exact continuous_const
    have hf_cont : Continuous f := by
      dsimp only [f]
      rw [show (fun t : ℝ ↦ (kaufmanOrthogParam n pos (path t)).det) =
          fun t : ℝ ↦ ∑ σ : Equiv.Perm (Fin (2 * n)),
            ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin (2 * n),
              kaufmanOrthogParam n pos (path t) (σ i) i by
        ext t; simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]]
      fun_prop
    have hf_sq : ∀ t : ℝ, f t * f t = 1 := fun t ↦ by
      have h := congrArg Matrix.det (kaufmanOrthogParam_mul_transpose hn pos (path t))
      rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h; exact h
    have hf_cases : ∀ t : ℝ, f t = 1 ∨ f t = -1 := fun t ↦ by
      have h := hf_sq t
      rcases mul_eq_zero.mp (by linarith : (f t - 1) * (f t + 1) = 0) with h1 | h2
      · left; linarith
      · right; linarith
    have hf01 : f 0 = f 1 := by
      by_contra hne
      rcases hf_cases 0 with h0 | h0 <;> rcases hf_cases 1 with h1 | h1
      · exact hne (h0.trans h1.symm)
      · have h0mem : (0 : ℝ) ∈ Set.Icc (f 1) (f 0) := by rw [h0, h1]; norm_num
        rcases intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hf_cont.continuousOn h0mem with
          ⟨t, _, ht⟩
        have := hf_sq t; rw [ht] at this; norm_num at this
      · have h0mem : (0 : ℝ) ∈ Set.Icc (f 0) (f 1) := by rw [h0, h1]; norm_num
        rcases intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hf_cont.continuousOn h0mem with
          ⟨t, _, ht⟩
        have := hf_sq t; rw [ht] at this; norm_num at this
      · exact hne (h0.trans h1.symm)
    have hp0 : path 0 = θ₀ := by ext r; simp [path]
    have hp1 : path 1 = θ := by ext r; simp [path]
    simpa [f, hp0, hp1] using hf01.symm
  rw [hdet_const]
  rcases spinLift_v0Spin_eq_diagSpin hn pos (le_refl (0 : ℝ)) (by norm_num : (0 : ℝ) < 1) with
    ⟨U, U_inv, _hU1, hU2, hUconj, hUpar⟩
  have hva0 : kaufmanVaSector n pos 0 = 1 := by
    rw [kaufmanVaSector_of_one_le hn]
    have h0 : ∀ k l : Fin (2 * n), kaufmanPlaneRot n k l 0 = 1 := fun k l ↦ by
      rw [kaufmanPlaneRot_def]; simp
    have hprod : (List.ofFn fun r : Fin (n - 1) ↦
        kaufmanPlaneRot n ⟨2 * r.val + 1, by omega⟩ ⟨2 * r.val + 2, by omega⟩
          (2 * ((0 : ℝ) : ℂ) * I)).prod = 1 := by
      refine List.prod_eq_one fun A hA ↦ ?_
      rcases List.mem_ofFn.mp hA with ⟨r, rfl⟩
      simpa using h0 _ _
    rw [hprod, one_mul]; simpa using h0 _ _
  have hv0_eq : kaufmanV0Spin n pos 0 1 = kaufmanDiagSpin n (fun _ ↦ 2) := by
    rw [kaufmanV0Spin_def, hva0, mul_one, kaufmanVbHalf_def, kaufmanDiagSpin_mul_add]
    congr 1; ext _r; norm_num
  have htr_par : ∀ δ : Fin n → ℝ,
      LinearMap.trace ℂ (QubitSpace n) (kaufmanParity n * kaufmanDiagSpin n δ) =
        ∏ r : Fin n, (2 * Real.sinh (δ r / 2) : ℂ) := by
    intro δ
    have h1 := trace_parityLinear_mul_kaufmanDiagSpin_pow 1 n 1 δ
    have h0 := trace_parityLinear_mul_kaufmanDiagSpin_pow 1 n 0 δ
    simp only [one_smul, zero_smul, add_zero, pow_one, smul_mul_assoc, add_mul, one_mul, map_smul,
      map_add, smul_eq_mul, zero_mul, Nat.cast_one, one_div] at h1 h0
    have h2 : (2⁻¹ : ℂ) ≠ 0 := by norm_num
    have hsub := mul_left_cancel₀ h2 (by linear_combination h1 - h0 :
      (2⁻¹ : ℂ) * LinearMap.trace ℂ (QubitSpace n) (kaufmanParity n * kaufmanDiagSpin n δ) =
        (2⁻¹ : ℂ) * ∏ r : Fin n, (2 * Real.sinh (2⁻¹ * δ r) : ℂ))
    simpa [div_eq_mul_inv, mul_comm] using hsub
  have htr_eq : LinearMap.trace ℂ (QubitSpace n) (kaufmanParity n * kaufmanV0Spin n pos 0 1) =
      ((kaufmanOrthogParam n pos θ₀).det : ℂ) *
        LinearMap.trace ℂ (QubitSpace n)
          (kaufmanParity n * kaufmanDiagSpin n (kaufmanSectorGamma n pos 0 1)) := by
    calc LinearMap.trace ℂ (QubitSpace n) (kaufmanParity n * kaufmanV0Spin n pos 0 1) =
          LinearMap.trace ℂ (QubitSpace n)
            (U_inv * U * (kaufmanParity n * kaufmanV0Spin n pos 0 1)) := by rw [hU2, one_mul]
      _ = LinearMap.trace ℂ (QubitSpace n)
            (U * (kaufmanParity n * kaufmanV0Spin n pos 0 1) * U_inv) := by
            rw [mul_assoc, LinearMap.trace_mul_comm]
      _ = LinearMap.trace ℂ (QubitSpace n)
            ((U * kaufmanParity n * U_inv) * (U * kaufmanV0Spin n pos 0 1 * U_inv)) := by
            congr 1
            calc _ = U * kaufmanParity n * 1 * kaufmanV0Spin n pos 0 1 * U_inv := by
                  simp [mul_assoc]
              _ = U * kaufmanParity n * (U_inv * U) * kaufmanV0Spin n pos 0 1 * U_inv := by
                  rw [hU2]
              _ = _ := by simp [mul_assoc]
      _ = _ := by rw [hUpar, hUconj, smul_mul_assoc, map_smul, smul_eq_mul]
  rw [hv0_eq, htr_par, htr_par] at htr_eq
  have hgamma01 : ∀ w : ℝ, kaufmanGammaAngle 0 1 w = 2 := fun w ↦ by
    rw [kaufmanGammaAngle_def, kaufmanMkDiag_def]
    simp [Real.arcosh_cosh (by norm_num : (0 : ℝ) ≤ 2)]
  have hsh1_ne : ((2 * Real.sinh 1 : ℝ) : ℂ) ^ n ≠ 0 := by
    have hpos : (0 : ℝ) < 2 * Real.sinh 1 := by
      linarith [Real.sinh_pos_iff.mpr (by norm_num : (0 : ℝ) < 1)]
    exact pow_ne_zero n (by exact_mod_cast hpos.ne')
  have hL :
      (∏ r : Fin n, (2 * Real.sinh ((2 : ℝ) / 2) : ℂ)) = ((2 * Real.sinh 1 : ℝ) : ℂ) ^ n := by
    simp
  have hR : (∏ r : Fin n, (2 * Real.sinh (kaufmanSectorGamma n pos 0 1 r / 2) : ℂ)) =
      (if pos then (1 : ℂ) else -1) * ((2 * Real.sinh 1 : ℝ) : ℂ) ^ n := by
    cases pos
    · have h0mem : (⟨0, by omega⟩ : Fin n) ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
      rw [← Finset.mul_prod_erase _ _ h0mem]
      have h0val : (2 * Real.sinh (kaufmanSectorGamma n false 0 1 ⟨0, by omega⟩ / 2) : ℂ) =
          -(2 * Real.sinh 1 : ℂ) := by
        simp [kaufmanSectorGamma_def, Real.sinh_neg]
      have hrest : (∏ r ∈ Finset.univ.erase ⟨0, by omega⟩,
          (2 * Real.sinh (kaufmanSectorGamma n false 0 1 r / 2) : ℂ)) =
          ((2 * Real.sinh 1 : ℝ) : ℂ) ^ (n - 1) := by
        have hcongr : ∀ r ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n),
            (2 * Real.sinh (kaufmanSectorGamma n false 0 1 r / 2) : ℂ) =
              ((2 * Real.sinh 1 : ℝ) : ℂ) := by
          intro r hr
          have hr0 : r.val ≠ 0 := fun h ↦ (Finset.mem_erase.mp hr).1 (Fin.ext h)
          simp [kaufmanSectorGamma_def, hr0, hgamma01]
        rw [Finset.prod_congr rfl hcongr, Finset.prod_const, Finset.card_erase_of_mem h0mem,
          Finset.card_univ, Fintype.card_fin]
      rw [h0val, hrest]
      simp only [Bool.false_eq_true, ↓reduceIte, Complex.ofReal_mul, Complex.ofReal_ofNat]
      rw [show (2 * (Real.sinh 1 : ℂ)) ^ n = (2 * (Real.sinh 1 : ℂ)) *
        (2 * (Real.sinh 1 : ℂ)) ^ (n - 1) by
          conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']]
      ring
    · simp [kaufmanSectorGamma_def, hgamma01]
  rw [hL, hR] at htr_eq
  have hdetC : ((kaufmanOrthogParam n pos θ₀).det : ℂ) = if pos then 1 else -1 := by
    have hmul : ((kaufmanOrthogParam n pos θ₀).det : ℂ) * (if pos then (1 : ℂ) else -1) = 1 :=
      mul_right_cancel₀ hsh1_ne (by linear_combination -htr_eq)
    cases pos
    · simp only [Bool.false_eq_true, ↓reduceIte] at hmul ⊢; linear_combination -hmul
    · simp only [↓reduceIte] at hmul ⊢; linear_combination hmul
  cases pos
  · exact Complex.ofReal_injective (by simpa using hdetC)
  · exact Complex.ofReal_injective (by simpa using hdetC)

/-- **Sector trace formula**: for $n \ge 1$, $a \ge 0$, $\bar{b} > 0$,
$\mathrm{Tr}(P^\pm (V_0^{\mathrm{spin},\pm})^m) =
\frac{1}{2}\bigl(\prod_r 2\cosh(\frac{m}{2}\gamma_r^\pm) +
\prod_r 2\sinh(\frac{m}{2}\gamma_r^\pm)\bigr)$. -/
theorem trace_kaufmanProj_mul_kaufmanV0Spin_pow (m : ℕ) {n : ℕ} (hn : 1 ≤ n) (pos : Bool)
    {a bDual : ℝ} (ha : 0 ≤ a) (hbDual : 0 < bDual) :
    LinearMap.trace ℂ (QubitSpace n)
        (kaufmanProj n pos * (kaufmanV0Spin n pos a bDual) ^ m) =
      (2⁻¹ : ℂ) *
        (∏ r : Fin n, (2 * Real.cosh (((m : ℝ) / 2) * kaufmanSectorGamma n pos a bDual r) : ℂ) +
          ∏ r : Fin n,
            (2 * Real.sinh (((m : ℝ) / 2) * kaufmanSectorGamma n pos a bDual r) : ℂ)) := by
  rcases spinLift_v0Spin_eq_diagSpin hn pos ha hbDual with ⟨U, U_inv, hU1, hU2, hUconj, hUpar⟩
  have hdet := det_kaufmanOrthogParam hn pos
    (fun t ↦ kaufmanDelta a bDual (kaufmanModeFreq n pos t))
  rw [hdet] at hUpar
  have hproj_conj : U * kaufmanProj n pos * U_inv =
      (2⁻¹ : ℂ) • (1 + (1 : ℂ) • kaufmanParity n) := by
    rw [kaufmanProj_def, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, mul_one, hU1,
      mul_smul_comm, smul_mul_assoc, hUpar, smul_smul]
    cases pos <;> simp
  have hpow_conj : U * (kaufmanV0Spin n pos a bDual) ^ m * U_inv =
      (kaufmanDiagSpin n (kaufmanSectorGamma n pos a bDual)) ^ m := by
    induction m with
    | zero => simp [hU1]
    | succ k ih =>
      rw [pow_succ, pow_succ, ← ih, ← hUconj]
      calc U * (kaufmanV0Spin n pos a bDual ^ k * kaufmanV0Spin n pos a bDual) * U_inv =
            U * kaufmanV0Spin n pos a bDual ^ k * 1 * kaufmanV0Spin n pos a bDual * U_inv := by
              simp [mul_assoc]
        _ = U * kaufmanV0Spin n pos a bDual ^ k * (U_inv * U) *
              kaufmanV0Spin n pos a bDual * U_inv := by rw [hU2]
        _ = _ := by simp [mul_assoc]
  calc LinearMap.trace ℂ (QubitSpace n) (kaufmanProj n pos * (kaufmanV0Spin n pos a bDual) ^ m) =
        LinearMap.trace ℂ (QubitSpace n)
          (U_inv * U * (kaufmanProj n pos * (kaufmanV0Spin n pos a bDual) ^ m)) := by
          rw [hU2, one_mul]
    _ = LinearMap.trace ℂ (QubitSpace n)
          (U * (kaufmanProj n pos * (kaufmanV0Spin n pos a bDual) ^ m) * U_inv) := by
          rw [mul_assoc, LinearMap.trace_mul_comm]
    _ = LinearMap.trace ℂ (QubitSpace n)
          ((U * kaufmanProj n pos * U_inv) *
            (U * (kaufmanV0Spin n pos a bDual) ^ m * U_inv)) := by
          congr 1
          calc _ = U * kaufmanProj n pos * 1 * (kaufmanV0Spin n pos a bDual) ^ m * U_inv := by
                simp [mul_assoc]
            _ = U * kaufmanProj n pos * (U_inv * U) *
                  (kaufmanV0Spin n pos a bDual) ^ m * U_inv := by rw [hU2]
            _ = _ := by simp [mul_assoc]
    _ = _ := by
          rw [hproj_conj, hpow_conj, trace_parityLinear_mul_kaufmanDiagSpin_pow, one_mul]

/-- **Kaufman's exact four-product partition formula for the 2D toroidal Ising model**:
for all $m \ge 1$, $n \ge 1$, $a \ge 0$, and $b > 0$ with $\bar{b} = \mathrm{dualCoupling}(b)$,
$$Z_{m,n}(a, b) = \frac{1}{2}(2 \sinh 2b)^{mn/2} \left(
  \prod_{r=0}^{n-1} 2\cosh\frac{m}{2}\gamma^+_r +
  \prod_{r=0}^{n-1} 2\sinh\frac{m}{2}\gamma^+_r +
  \prod_{r=0}^{n-1} 2\cosh\frac{m}{2}\gamma^-_r +
  \prod_{r=0}^{n-1} 2\sinh\frac{m}{2}\gamma^-_r \right).$$ -/
theorem torusPartition_eq_kaufman {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 < b) :
    torusPartition m n a b =
      (1 / 2 : ℝ) * (2 * Real.sinh (2 * b)) ^ (((m * n : ℕ) : ℝ) / 2) *
        (∏ r : Fin n, (2 * Real.cosh (((m : ℝ) / 2) *
            kaufmanSectorGamma n true a (dualCoupling b) r)) +
          ∏ r : Fin n, (2 * Real.sinh (((m : ℝ) / 2) *
            kaufmanSectorGamma n true a (dualCoupling b) r)) +
          ∏ r : Fin n, (2 * Real.cosh (((m : ℝ) / 2) *
            kaufmanSectorGamma n false a (dualCoupling b) r)) +
          ∏ r : Fin n, (2 * Real.sinh (((m : ℝ) / 2) *
            kaufmanSectorGamma n false a (dualCoupling b) r))) := by
  have hbDual : 0 < dualCoupling b := dualCoupling_pos hb
  have hC : (torusPartition m n a b : ℂ) =
      (((1 / 2 : ℝ) * (2 * Real.sinh (2 * b)) ^ (((m * n : ℕ) : ℝ) / 2) *
        (∏ r : Fin n, (2 * Real.cosh (((m : ℝ) / 2) *
            kaufmanSectorGamma n true a (dualCoupling b) r)) +
          ∏ r : Fin n, (2 * Real.sinh (((m : ℝ) / 2) *
            kaufmanSectorGamma n true a (dualCoupling b) r)) +
          ∏ r : Fin n, (2 * Real.cosh (((m : ℝ) / 2) *
            kaufmanSectorGamma n false a (dualCoupling b) r)) +
          ∏ r : Fin n, (2 * Real.sinh (((m : ℝ) / 2) *
            kaufmanSectorGamma n false a (dualCoupling b) r))) : ℝ) : ℂ) := by
    rw [trace_kaufmanTransfer_pow_eq_sector_sum hm hn a hb,
      trace_kaufmanProj_mul_kaufmanV0Spin_pow m hn true ha hbDual,
      trace_kaufmanProj_mul_kaufmanV0Spin_pow m hn false ha hbDual]
    simp only [Nat.cast_mul, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_prod,
      Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
    ring
  exact_mod_cast hC

/-! ### 2. Isotropic Critical Point & Low-Temperature Degeneracy -/

/-- Dual hyperbolic cotangent identity $\cosh(2\bar{b}) = \coth(2b) = \cosh(2b) / \sinh(2b)$
for $b > 0$. -/
theorem cosh_two_mul_dualCoupling_eq_coth {b : ℝ} (hb : 0 < b) :
    Real.cosh (2 * dualCoupling b) = Real.cosh (2 * b) / Real.sinh (2 * b) := by
  have hsh : 0 < Real.sinh (2 * b) := Real.sinh_pos_iff.mpr (by linarith)
  have hsh_dual : Real.sinh (2 * dualCoupling b) = (Real.sinh (2 * b))⁻¹ :=
    eq_inv_of_mul_eq_one_right (sinh_two_mul_dualCoupling hb)
  have hsq : Real.cosh (2 * dualCoupling b) ^ 2 = (Real.cosh (2 * b) / Real.sinh (2 * b)) ^ 2 := by
    have h1 := Real.cosh_sq_sub_sinh_sq (2 * dualCoupling b)
    have h2 := Real.cosh_sq_sub_sinh_sq (2 * b)
    rw [hsh_dual] at h1
    field_simp [hsh.ne'] at h1 ⊢
    nlinarith
  have hpos1 : 0 < Real.cosh (2 * dualCoupling b) := Real.cosh_pos _
  have hpos2 : 0 < Real.cosh (2 * b) / Real.sinh (2 * b) := div_pos (Real.cosh_pos _) hsh
  nlinarith

/-- Isotropic hyperbolic law of cosines for $a = b > 0$:
$\cosh \gamma(w) = \coth(2b)\cosh(2b) - \cos(w)$. -/
theorem cosh_kaufmanGammaAngle_isotropic {b : ℝ} (hb : 0 < b) (w : ℝ) :
    Real.cosh (kaufmanGammaAngle b (dualCoupling b) w) =
      (Real.cosh (2 * b) / Real.sinh (2 * b)) * Real.cosh (2 * b) - Real.cos w := by
  rw [cosh_kaufmanGammaAngle, cosh_two_mul_dualCoupling_eq_coth hb]
  have hmul := sinh_two_mul_dualCoupling hb
  linear_combination -Real.cos w * hmul

/-- Zero-momentum isotropic excitation identity for $b > 0$:
$\cosh \gamma_0 = \cosh(2(\bar{b} - b))$. -/
theorem cosh_kaufmanGammaAngle_zero_isotropic {b : ℝ} (hb : 0 < b) :
    Real.cosh (kaufmanGammaAngle b (dualCoupling b) 0) = Real.cosh (2 * (dualCoupling b - b)) := by
  rw [cosh_kaufmanGammaAngle_isotropic hb 0, Real.cos_zero,
    show 2 * (dualCoupling b - b) = 2 * dualCoupling b - 2 * b by ring, Real.cosh_sub,
    cosh_two_mul_dualCoupling_eq_coth hb,
    mul_comm (Real.sinh (2 * dualCoupling b)) (Real.sinh (2 * b)),
    sinh_two_mul_dualCoupling hb]

/-- The isotropic zero-mode gap $\gamma_0$ vanishes uniquely at Onsager's critical coupling
$H_c = \frac{1}{2}\ln(1 + \sqrt{2})$. -/
theorem kaufmanGammaAngle_zero_eq_zero_iff {b : ℝ} (hb : 0 < b) :
    kaufmanGammaAngle b (dualCoupling b) 0 = 0 ↔ b = criticalCoupling := by
  constructor
  · intro h0
    have hch := cosh_kaufmanGammaAngle_zero_isotropic hb
    rw [h0, Real.cosh_zero] at hch
    have hdiff : 2 * (dualCoupling b - b) = 0 := by
      have hsq := Real.cosh_sq_sub_sinh_sq (2 * (dualCoupling b - b))
      rw [← hch] at hsq
      have hsh0 : Real.sinh (2 * (dualCoupling b - b)) = 0 := by nlinarith
      exact Real.sinh_eq_zero.mp hsh0
    have hdual : dualCoupling b = b := by linarith
    have hprod := sinh_two_mul_dualCoupling hb
    rw [hdual] at hprod
    have hsh1 : Real.sinh (2 * b) = 1 := by
      have hpos : 0 < Real.sinh (2 * b) := Real.sinh_pos_iff.mpr (by linarith)
      nlinarith
    have hsinh_eq : Real.sinh (2 * b) = Real.sinh (2 * criticalCoupling) := by
      rw [hsh1, sinh_two_criticalCoupling]
    linarith [Real.sinh_strictMono.injective hsinh_eq]
  · rintro rfl
    have hch : Real.cosh
        (kaufmanGammaAngle criticalCoupling (dualCoupling criticalCoupling) 0) = 1 := by
      calc Real.cosh (kaufmanGammaAngle criticalCoupling (dualCoupling criticalCoupling) 0) =
            Real.cosh (2 * (dualCoupling criticalCoupling - criticalCoupling)) :=
              cosh_kaufmanGammaAngle_zero_isotropic criticalCoupling_pos
        _ = 1 := by rw [dualCoupling_criticalCoupling, sub_self, mul_zero, Real.cosh_zero]
    have hsq := Real.cosh_sq_sub_sinh_sq
      (kaufmanGammaAngle criticalCoupling (dualCoupling criticalCoupling) 0)
    rw [hch] at hsq
    have hsh0 :
        Real.sinh (kaufmanGammaAngle criticalCoupling (dualCoupling criticalCoupling) 0) = 0 := by
      nlinarith
    exact Real.sinh_eq_zero.mp hsh0

/-- **Critical-point minimization**: the isotropic spectral constant $\cosh(2\bar{b})\cosh(2b)$
has vanishing derivative on $(0, \infty)$ if and only if $b = H_c$. -/
theorem deriv_cosh_dualCoupling_mul_cosh_eq_zero_iff {b : ℝ} (hb : 0 < b) :
    deriv (fun x ↦ Real.cosh (2 * dualCoupling x) * Real.cosh (2 * x)) b = 0 ↔
      b = criticalCoupling := by
  have hev : (fun x ↦ Real.cosh (2 * dualCoupling x) * Real.cosh (2 * x)) =ᶠ[nhds b]
      (fun x ↦ Real.cosh (2 * x) ^ 2 / Real.sinh (2 * x)) := by
    filter_upwards [Ioi_mem_nhds hb] with x hx
    rw [cosh_two_mul_dualCoupling_eq_coth hx]; ring
  have hsh : Real.sinh (2 * b) ≠ 0 := (Real.sinh_pos_iff.mpr (by linarith)).ne'
  have h2x : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 b := by
    simpa using (hasDerivAt_id b).const_mul 2
  have hch : HasDerivAt (fun x : ℝ ↦ Real.cosh (2 * x)) (Real.sinh (2 * b) * 2) b :=
    (Real.hasDerivAt_cosh (2 * b)).comp b h2x
  have hshd : HasDerivAt (fun x : ℝ ↦ Real.sinh (2 * x)) (Real.cosh (2 * b) * 2) b :=
    (Real.hasDerivAt_sinh (2 * b)).comp b h2x
  have hsqd : HasDerivAt (fun x : ℝ ↦ Real.cosh (2 * x) ^ 2)
      (2 * Real.cosh (2 * b) ^ (2 - 1) * (Real.sinh (2 * b) * 2)) b := hch.pow 2
  have hquot := hsqd.div hshd hsh
  rw [hev.deriv_eq]
  change deriv ((fun x ↦ Real.cosh (2 * x) ^ 2) / (fun x ↦ Real.sinh (2 * x))) b = 0 ↔ _
  rw [hquot.deriv]
  have hnum : (2 * Real.cosh (2 * b) ^ (2 - 1) * (Real.sinh (2 * b) * 2) * Real.sinh (2 * b) -
      Real.cosh (2 * b) ^ 2 * (Real.cosh (2 * b) * 2)) =
      2 * Real.cosh (2 * b) * (Real.sinh (2 * b) ^ 2 - 1) := by
    have hcs := Real.cosh_sq_sub_sinh_sq (2 * b)
    simp only [Nat.reduceSub, pow_one]
    linear_combination -2 * Real.cosh (2 * b) * hcs
  rw [hnum, div_eq_zero_iff]
  have hch_pos : 0 < Real.cosh (2 * b) := Real.cosh_pos (2 * b)
  have hsh_pos : 0 < Real.sinh (2 * b) := Real.sinh_pos_iff.mpr (by linarith)
  constructor
  · rintro (h0 | hden)
    · have hsh2 : Real.sinh (2 * b) ^ 2 = 1 := by nlinarith
      have hsh1 : Real.sinh (2 * b) = 1 := by nlinarith
      have hsinh_eq : Real.sinh (2 * b) = Real.sinh (2 * criticalCoupling) := by
        rw [hsh1, sinh_two_criticalCoupling]
      linarith [Real.sinh_strictMono.injective hsinh_eq]
    · exact absurd (sq_eq_zero_iff.mp hden) hsh
  · rintro rfl; left; rw [sinh_two_criticalCoupling]; ring

/-- Low-temperature asymptotic degeneracy factor
$\eta(m, n, \gamma) = 1 + \prod_{r=0}^{n-1} \tanh\!\left(\frac{m}{2}\gamma_r\right)$. -/
noncomputable def kaufmanDegeneracyEta (m n : ℕ) (γ : Fin n → ℝ) : ℝ :=
  1 + ∏ r : Fin n, Real.tanh (((m : ℝ) / 2) * γ r)

/-- Definitional formula for `kaufmanDegeneracyEta`. -/
theorem kaufmanDegeneracyEta_def (m n : ℕ) (γ : Fin n → ℝ) :
    kaufmanDegeneracyEta m n γ = 1 + ∏ r : Fin n, Real.tanh (((m : ℝ) / 2) * γ r) := by
  rfl

/-- Strict lower bound $1 < \eta$ for $m \ge 1$ and strictly positive $\gamma_r > 0$. -/
theorem one_lt_kaufmanDegeneracyEta {m n : ℕ} (hm : 1 ≤ m) {γ : Fin n → ℝ}
    (hγ : ∀ r : Fin n, 0 < γ r) : 1 < kaufmanDegeneracyEta m n γ := by
  rw [kaufmanDegeneracyEta_def]
  have hprod : 0 < ∏ r : Fin n, Real.tanh (((m : ℝ) / 2) * γ r) := by
    refine Finset.prod_pos fun r _ ↦ tanh_pos_of_pos ?_
    have _hmR : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    positivity [hγ r]
  linarith

/-- Strict upper bound $\eta < 2$ for $m \ge 1$, $n \ge 1$, and strictly positive $\gamma_r > 0$. -/
theorem kaufmanDegeneracyEta_lt_two {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) {γ : Fin n → ℝ}
    (hγ : ∀ r : Fin n, 0 < γ r) : kaufmanDegeneracyEta m n γ < 2 := by
  rw [kaufmanDegeneracyEta_def]
  have hmem : (⟨0, by omega⟩ : Fin n) ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
  have hprod_lt : (∏ r : Fin n, Real.tanh (((m : ℝ) / 2) * γ r)) < 1 := by
    rw [← Finset.mul_prod_erase _ _ hmem]
    have h0_lt : Real.tanh (((m : ℝ) / 2) * γ ⟨0, by omega⟩) < 1 :=
      (abs_lt.mp (abs_tanh_lt_one _)).2
    have hrest_pos : 0 < ∏ r ∈ Finset.univ.erase ⟨0, by omega⟩,
        Real.tanh (((m : ℝ) / 2) * γ r) := by
      refine Finset.prod_pos fun r _ ↦ tanh_pos_of_pos ?_
      have _hmR : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
      positivity [hγ r]
    have hrest_le : (∏ r ∈ Finset.univ.erase ⟨0, by omega⟩,
        Real.tanh (((m : ℝ) / 2) * γ r)) ≤ 1 := by
      refine Finset.prod_le_one₀ (fun r _ ↦ ?_) (fun r _ ↦ ?_)
      · have _hmR : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
        exact (tanh_pos_of_pos (by positivity [hγ r])).le
      · exact (abs_lt.mp (abs_tanh_lt_one _)).2.le
    nlinarith
  linarith

/-- Asymptotic two-fold degeneracy below $T_c$: $\lim_{m \to \infty} \eta(m, n, \gamma) = 2$
whenever every $\gamma_r > 0$. -/
theorem tendsto_kaufmanDegeneracyEta (n : ℕ) {γ : Fin n → ℝ} (hγ : ∀ r : Fin n, 0 < γ r) :
    Filter.Tendsto (fun m : ℕ ↦ kaufmanDegeneracyEta m n γ) Filter.atTop (nhds 2) := by
  have hterm : ∀ r : Fin n,
      Filter.Tendsto (fun m : ℕ ↦ Real.tanh (((m : ℝ) / 2) * γ r)) Filter.atTop (nhds 1) := by
    intro r
    have harg : Filter.Tendsto (fun m : ℕ ↦ ((m : ℝ) / 2) * γ r) Filter.atTop Filter.atTop := by
      have hpos : (0 : ℝ) < γ r / 2 := half_pos (hγ r)
      have hlin : (fun m : ℕ ↦ ((m : ℝ) / 2) * γ r) = fun m : ℕ ↦ (m : ℝ) * (γ r / 2) := by
        ext m; ring
      rw [hlin]
      exact tendsto_natCast_atTop_atTop.atTop_mul_const hpos
    exact Real.tendsto_tanh_atTop.comp harg
  have hprod : Filter.Tendsto (fun m : ℕ ↦ ∏ r : Fin n, Real.tanh (((m : ℝ) / 2) * γ r))
      Filter.atTop (nhds 1) := by
    have h1 : Filter.Tendsto (fun m : ℕ ↦ ∏ r : Fin n, Real.tanh (((m : ℝ) / 2) * γ r))
        Filter.atTop (nhds (∏ _r : Fin n, (1 : ℝ))) :=
      tendsto_finsetProd Finset.univ fun r _ ↦ hterm r
    simpa using h1
  simpa [kaufmanDegeneracyEta_def, show (1 : ℝ) + 1 = 2 by norm_num] using hprod.const_add 1

end Papers.arxiv_2504_09661
