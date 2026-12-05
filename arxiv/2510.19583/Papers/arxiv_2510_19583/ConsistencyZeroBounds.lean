module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subhrajyoty Roy, Abhik Ghosh, Ayanendranath
   Basu, "Robust Rank Estimation for Noisy Matrices", arXiv:2510.19583 (v1),
   https://arxiv.org/abs/2510.19583. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_19583.ConsistencyOne
public import Papers.arxiv_2510_19583.ConsistencyZeroEnergy

/-!
# Deterministic Perturbation Bounds for Rank-Zero DICMR Refutation (`arXiv:2510.19583v1`)

Provides the orthonormal basis vector helper, measurable i.i.d. Gaussian modification lemma,
higher-moment score perturbation error bound `rankZeroPerturbErr` and its decay under $n/p \to c$,
and the core deterministic comparison theorem `dicmrNormal_rank1_lt_rank0_of_good` showing that
on any good noise event with $1 < \alpha c$, aligning a rank-one candidate with row $0$'s DPD
score strictly beats rank $0$ under `dicmrNormal`.

## Main declarations

* `Papers.«arxiv-2510.19583».basisCol_isOrthonormalCols`: standard basis column matrix is
  orthonormal.
* `Papers.«arxiv-2510.19583».measurable_ae_copy_iid_gaussian`: replaces a.e.-measurable i.i.d.
  Gaussian entries with measurable copies preserving independence and laws.
* `Papers.«arxiv-2510.19583».rankZeroPerturbErr`: explicit $o(1)$ deterministic error budget for
  cubic-Taylor and MVT shifts in the rank-one perturbation argument.
* `Papers.«arxiv-2510.19583».tendsto_zero_rankZeroPerturbErr`: convergence of
  `rankZeroPerturbErr` to $0$ as $n, p \to \infty$ with $n/p \to c > 0$.
* `Papers.«arxiv-2510.19583».dicmrNormal_rank1_lt_rank0_of_good`: deterministic inequality
  `dicmrNormal α θ₁ X < dicmrNormal α θ₀ X` on good noise matrices $E$.

## Source correspondence

* Support infrastructure for Section 4.1 (`\label{thm:rank-selection-consistency-zero}`,
  `main.tex:287-307`) and Appendix A.2 (`\label{appendix:rank-proof-zero}`, `main.tex:555-620`).
-/

public section

open scoped BigOperators ENNReal Matrix NNReal Topology
open Filter MeasureTheory ProbabilityTheory Real Set

namespace Papers.arxiv_2510_19583

/-- First standard basis column matrix in $\mathbb{R}^{n \times 1}$ has orthonormal columns when
$0 < n$. -/
lemma basisCol_isOrthonormalCols {n : ℕ} (hn : 0 < n) :
    (Matrix.of fun (i : Fin n) (_ : Fin 1) ↦ if i.1 = 0 then (1 : ℝ) else 0).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff]; ext a b; fin_cases a; fin_cases b
  let i₀ : Fin n := ⟨0, hn⟩
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply_eq]
  rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ by
    have hv : i.1 ≠ 0 := fun h0 ↦ hi (Fin.ext h0)
    simp [hv]) (fun hm ↦ absurd (Finset.mem_univ i₀) hm)]
  simp [i₀]

/-- Measurable a.e.-equal modification of an i.i.d. standard Gaussian array preserving `iIndepFun`
and `HasLaw`. -/
lemma measurable_ae_copy_iid_gaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n p : ℕ} {E : Fin n × Fin p → Ω → ℝ} (hindep : iIndepFun E P)
    (hlaw : ∀ idx, HasLaw (E idx) (gaussianReal 0 1) P) :
    ∃ E' : Fin n × Fin p → Ω → ℝ,
      (∀ idx, Measurable (E' idx)) ∧ iIndepFun E' P ∧
      (∀ idx, HasLaw (E' idx) (gaussianReal 0 1) P) ∧
      P (⋃ idx : Fin n × Fin p, {ω | E' idx ω ≠ E idx ω}) = 0 := by
  let E' : Fin n × Fin p → Ω → ℝ := fun idx ↦ (hlaw idx).aemeasurable.mk (E idx)
  have hmeas : ∀ idx, Measurable (E' idx) := fun idx ↦ (hlaw idx).aemeasurable.measurable_mk
  have hae : ∀ idx, E idx =ᵐ[P] E' idx := fun idx ↦ (hlaw idx).aemeasurable.ae_eq_mk
  exact ⟨E', hmeas, hindep.congr hae, fun idx ↦ (hlaw idx).congr (hae idx).symm,
    measure_iUnion_null fun idx ↦ ae_iff.mp (hae idx).symm⟩

private lemma sum_abs_pow_add_two_le {ι : Type*} (s : Finset ι) {w : ι → ℝ} {B : ℝ}
    (hw_bd : ∀ j ∈ s, |w j| ≤ B) (hw_sq : ∑ j ∈ s, (w j) ^ 2 = 1) (k : ℕ) :
    ∑ j ∈ s, |w j| ^ (k + 2) ≤ B ^ k := by
  have hterm (j : ι) (hj : j ∈ s) : |w j| ^ (k + 2) ≤ B ^ k * (w j) ^ 2 := by
    rw [pow_add, pow_two, ← sq_abs (w j), ← pow_two]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hw_bd j hj) k) (sq_nonneg _)
  exact (Finset.sum_le_sum hterm).trans_eq (by rw [← Finset.mul_sum, hw_sq, mul_one])

private lemma sum_v_pows_le {n p : ℕ} (hn : 0 < n) (hp : p ≠ 0) {α : ℝ} (hα : 0 < α)
    (E : Fin n → Fin p → ℝ)
    (hSv : (1 / 2 : ℝ) * (p : ℝ) * gaussScoreW_const α ≤ rowZeroEnergy α E) :
    let K_v := (1 + 2 / α) * (2 * Real.pi) ^ (-α / 2) * Real.sqrt (2 / gaussScoreW_const α)
    let v := rowZeroUnitV α E
    (∑ j : Fin p, |v j| ^ 3 ≤ K_v * (p : ℝ) ^ (-(1 : ℝ) / 2)) ∧
      (∑ j : Fin p, (v j) ^ 4 ≤ K_v ^ 2 * (p : ℝ) ^ (-1 : ℝ)) ∧
      (∑ j : Fin p, |v j| ^ 5 ≤ K_v ^ 3 * (p : ℝ) ^ (-(3 : ℝ) / 2)) ∧
      (∑ j : Fin p, (v j) ^ 6 ≤ K_v ^ 4 * (p : ℝ) ^ (-2 : ℝ)) := by
  dsimp only
  let M_W := (1 + 2 / α) * (2 * Real.pi) ^ (-α / 2)
  let c₂ := gaussScoreW_const α
  let K_v := M_W * Real.sqrt (2 / c₂)
  have hc₂ : 0 < c₂ := gaussScoreW_const_pos (by linarith : -1 / 2 < α)
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp)
  have hSv_pos : 0 < rowZeroEnergy α E := lt_of_lt_of_le (by positivity) hSv
  have hK_v : 0 ≤ K_v := by dsimp [K_v, M_W]; positivity
  have hv_bd (j : Fin p) : |rowZeroUnitV α E j| ≤ K_v * (p : ℝ) ^ (-(1 : ℝ) / 2) := by
    rw [rowZeroUnitV_eq_of_pos hn _ _ hSv_pos, abs_div, abs_of_pos (Real.sqrt_pos.mpr hSv_pos)]
    have hsq : (|gaussScoreW α (E ⟨0, hn⟩ j)| / Real.sqrt (rowZeroEnergy α E)) ^ 2 ≤
        (K_v * (p : ℝ) ^ (-(1 : ℝ) / 2)) ^ 2 := by
      rw [div_pow, Real.sq_sqrt hSv_pos.le, mul_pow, ← Real.rpow_natCast ((p : ℝ) ^ _) 2,
        ← Real.rpow_mul hp_pos.le, show (-(1 : ℝ) / 2) * (2 : ℕ) = -1 by norm_num,
        Real.rpow_neg_one, show K_v ^ 2 = M_W ^ 2 * (2 / c₂) by
          dsimp [K_v]; rw [mul_pow, Real.sq_sqrt (by positivity)]]
      have hnum : |gaussScoreW α (E ⟨0, hn⟩ j)| ^ 2 ≤ M_W ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) (abs_gaussScoreW_le hα _) 2
      exact (div_le_div₀ (by positivity) hnum (by positivity) hSv).trans_eq (by
        dsimp [c₂]; field_simp [hp_pos.ne', hc₂.ne'])
    exact (abs_le_of_sq_le_sq' hsq (by positivity)).2
  have hsq := sum_sq_rowZeroUnitV hp α E
  have h3 := sum_abs_pow_add_two_le Finset.univ (fun j _ ↦ hv_bd j) hsq 1
  have h4 := sum_abs_pow_add_two_le Finset.univ (fun j _ ↦ hv_bd j) hsq 2
  have h5 := sum_abs_pow_add_two_le Finset.univ (fun j _ ↦ hv_bd j) hsq 3
  have h6 := sum_abs_pow_add_two_le Finset.univ (fun j _ ↦ hv_bd j) hsq 4
  have hp_pow (k : ℕ) : ((p : ℝ) ^ (-(1 : ℝ) / 2)) ^ k = (p : ℝ) ^ (-(k : ℝ) / 2) := by
    rw [← Real.rpow_natCast ((p : ℝ) ^ _) k, ← Real.rpow_mul hp_pos.le]; congr 1; ring
  have h4e : ∑ j : Fin p, (rowZeroUnitV α E j) ^ 4 = ∑ j : Fin p, |rowZeroUnitV α E j| ^ 4 :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
  have h6e : ∑ j : Fin p, (rowZeroUnitV α E j) ^ 6 = ∑ j : Fin p, |rowZeroUnitV α E j| ^ 6 :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, pow_mul, sq_abs]
  have hkv : K_v = (1 + 2 / α) * (2 * Real.pi) ^ (-α / 2) *
      Real.sqrt (2 / gaussScoreW_const α) := rfl
  refine ⟨by simpa only [pow_one] using h3,
    h4e ▸ h4.trans_eq ?_, h5.trans_eq ?_, h6e ▸ h6.trans_eq ?_⟩
  · rw [mul_pow, hp_pow 2, show -((2 : ℕ) : ℝ) / 2 = -1 by norm_num, hkv]
  · rw [mul_pow, hp_pow 3, show -((3 : ℕ) : ℝ) / 2 = -(3 : ℝ) / 2 by norm_num, hkv]
  · rw [mul_pow, hp_pow 4, show -((4 : ℕ) : ℝ) / 2 = -2 by norm_num, hkv]

private lemma sum_u_pows_le {n p : ℕ} (hn : 4 ≤ n) {α : ℝ} (hα : 0 < α) (E : Fin n → Fin p → ℝ)
    (hSy : (1 / 4 : ℝ) * (n : ℝ) * gaussScoreW_const α ≤ rowScoreEnergy α E)
    (hy4 : ∑ i : Fin n, (rowScoreY α E i) ^ 4 ≤ (n : ℝ) ^ ((5 : ℝ) / 4)) :
    let c₂ := gaussScoreW_const α
    let u := rowScoreUnitU α E
    (∑ i : Fin n, |u i| ^ 3 ≤ (4 / c₂) * (n : ℝ) ^ (-(3 : ℝ) / 8)) ∧
      (∑ i : Fin n, (u i) ^ 4 ≤ (16 / c₂ ^ 2) * (n : ℝ) ^ (-(3 : ℝ) / 4)) ∧
      (∑ i : Fin n, |u i| ^ 5 ≤ (16 / c₂ ^ 2) * (n : ℝ) ^ (-(3 : ℝ) / 4)) ∧
      (∑ i : Fin n, (u i) ^ 6 ≤ (16 / c₂ ^ 2) * (n : ℝ) ^ (-(3 : ℝ) / 4)) := by
  dsimp only
  let c₂ := gaussScoreW_const α
  have hc₂ : 0 < c₂ := gaussScoreW_const_pos (by linarith : -1 / 2 < α)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hSy_pos : 0 < rowScoreEnergy α E := lt_of_lt_of_le (by positivity) hSy
  have hsq : ∑ i : Fin n, (rowScoreUnitU α E i) ^ 2 = 1 :=
    sum_sq_rowScoreUnitU (by omega) α E
  have hu_bd (i : Fin n) : |rowScoreUnitU α E i| ≤ 1 := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_one.mpr ((Finset.single_le_sum (f := fun k ↦ (rowScoreUnitU α E k) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)).trans hsq.le)
  have hu4 : ∑ i : Fin n, (rowScoreUnitU α E i) ^ 4 ≤
      (16 / c₂ ^ 2) * (n : ℝ) ^ (-(3 : ℝ) / 4) := by
    have hterm (i : Fin n) :
        (rowScoreUnitU α E i) ^ 4 ≤ (rowScoreY α E i) ^ 4 / (rowScoreEnergy α E) ^ 2 := by
      by_cases hi0 : i.1 = 0
      · rw [rowScoreUnitU_zero_of_pos α E hSy_pos hi0]; norm_num; positivity
      · rw [rowScoreUnitU_ne_zero_of_pos α E hSy_pos hi0, div_pow,
          show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, Real.sq_sqrt hSy_pos.le]
    have hden : ((1 / 4 : ℝ) * (n : ℝ) * c₂) ^ 2 ≤ (rowScoreEnergy α E) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hSy 2
    calc ∑ i : Fin n, (rowScoreUnitU α E i) ^ 4
        ≤ (∑ i : Fin n, (rowScoreY α E i) ^ 4) / (rowScoreEnergy α E) ^ 2 := by
          rw [Finset.sum_div]; exact Finset.sum_le_sum fun i _ ↦ hterm i
      _ ≤ (n : ℝ) ^ ((5 : ℝ) / 4) / ((1 / 4 : ℝ) * (n : ℝ) * c₂) ^ 2 :=
          div_le_div₀ (by positivity) hy4 (by positivity) hden
      _ = (16 / c₂ ^ 2) * ((n : ℝ) ^ ((5 : ℝ) / 4) * ((n : ℝ) ^ (2 : ℝ))⁻¹) := by
          rw [Real.rpow_two]; ring
      _ = (16 / c₂ ^ 2) * (n : ℝ) ^ (-(3 : ℝ) / 4) := by
          rw [← Real.rpow_neg hn_pos.le, ← Real.rpow_add hn_pos]; congr 2; norm_num
  have hu3 : ∑ i : Fin n, |rowScoreUnitU α E i| ^ 3 ≤
      (4 / c₂) * (n : ℝ) ^ (-(3 : ℝ) / 8) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
      (fun i ↦ |rowScoreUnitU α E i|) (fun i ↦ (rowScoreUnitU α E i) ^ 2)
    have h3eq : (∑ i : Fin n, |rowScoreUnitU α E i| * (rowScoreUnitU α E i) ^ 2) =
        ∑ i : Fin n, |rowScoreUnitU α E i| ^ 3 :=
      Finset.sum_congr rfl fun i _ ↦ by rw [← sq_abs (rowScoreUnitU α E i)]; ring
    have h2eq : ∑ i : Fin n, |rowScoreUnitU α E i| ^ 2 = 1 := by
      simpa only [sq_abs] using hsq
    have h4eq : ∑ i : Fin n, ((rowScoreUnitU α E i) ^ 2) ^ 2 =
        ∑ i : Fin n, (rowScoreUnitU α E i) ^ 4 :=
      Finset.sum_congr rfl fun i _ ↦ by ring
    rw [h3eq, h2eq, h4eq, one_mul] at hcs
    have hsq_bd : (∑ i : Fin n, |rowScoreUnitU α E i| ^ 3) ^ 2 ≤
        ((4 / c₂) * (n : ℝ) ^ (-(3 : ℝ) / 8)) ^ 2 := by
      refine hcs.trans (hu4.trans_eq ?_)
      rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ _) 2, ← Real.rpow_mul hn_pos.le,
        show (-(3 : ℝ) / 8) * ((2 : ℕ) : ℝ) = -(3 : ℝ) / 4 by norm_num]
      ring
    exact (abs_le_of_sq_le_sq' hsq_bd (by positivity)).2
  have hu5 : ∑ i : Fin n, |rowScoreUnitU α E i| ^ 5 ≤
      (16 / c₂ ^ 2) * (n : ℝ) ^ (-(3 : ℝ) / 4) := by
    refine (Finset.sum_le_sum fun i _ ↦ ?_).trans hu4
    calc |rowScoreUnitU α E i| ^ 5
        = |rowScoreUnitU α E i| * ((rowScoreUnitU α E i) ^ 2) ^ 2 := by
          rw [← sq_abs (rowScoreUnitU α E i)]; ring
      _ ≤ 1 * ((rowScoreUnitU α E i) ^ 2) ^ 2 :=
          mul_le_mul_of_nonneg_right (hu_bd i) (by positivity)
      _ = (rowScoreUnitU α E i) ^ 4 := by ring
  have hu6 : ∑ i : Fin n, (rowScoreUnitU α E i) ^ 6 ≤
      (16 / c₂ ^ 2) * (n : ℝ) ^ (-(3 : ℝ) / 4) := by
    refine (Finset.sum_le_sum fun i _ ↦ ?_).trans hu4
    have h1 : (rowScoreUnitU α E i) ^ 2 ≤ 1 := by
      rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (hu_bd i)
    calc (rowScoreUnitU α E i) ^ 6
        = (rowScoreUnitU α E i) ^ 2 * (rowScoreUnitU α E i) ^ 4 := by ring
      _ ≤ 1 * (rowScoreUnitU α E i) ^ 4 :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (rowScoreUnitU α E i) ^ 4 := one_mul _
  exact ⟨hu3, hu4, hu5, hu6⟩

/-- Deterministic perturbation error envelope collecting quadratic score remainder, cubic-through-
sextic Taylor bounds, and MVT scale-shift remainder for row-0 aligned rank-one perturbations. -/
noncomputable def rankZeroPerturbErr (α C₃ C₄ C₅ C₆ : ℝ) (n p : ℕ) : ℝ :=
  let c₁ := gaussScoreC1 α
  let c₂ := gaussScoreW_const α
  let sTilde := Real.sqrt ((n : ℝ) * c₂) / c₁
  let M_W := (1 + 2 / α) * (2 * Real.pi) ^ (-α / 2)
  let K_v := M_W * Real.sqrt (2 / c₂)
  (c₂ / c₁ ^ 2) * (p : ℝ) ^ (-(1 : ℝ) / 8) +
    C₃ * (sTilde ^ 3 / (n : ℝ)) * ((4 / c₂) * (n : ℝ) ^ (-(3 : ℝ) / 8)) *
      (K_v * (p : ℝ) ^ (-(1 : ℝ) / 2)) +
    C₄ * (sTilde ^ 4 / (n : ℝ)) * ((16 / c₂ ^ 2) * (n : ℝ) ^ (-(3 : ℝ) / 4)) *
      (K_v ^ 2 * (p : ℝ) ^ (-1 : ℝ)) +
    C₅ * (sTilde ^ 5 / (n : ℝ)) * ((16 / c₂ ^ 2) * (n : ℝ) ^ (-(3 : ℝ) / 4)) *
      (K_v ^ 3 * (p : ℝ) ^ (-(3 : ℝ) / 2)) +
    C₆ * (sTilde ^ 6 / (n : ℝ)) * ((16 / c₂ ^ 2) * (n : ℝ) ^ (-(3 : ℝ) / 4)) *
      (K_v ^ 4 * (p : ℝ) ^ (-2 : ℝ)) +
    3 * α * (2 * Real.pi) ^ (-α / 2) * ((n : ℝ) * (p : ℝ)) ^ (-(5 : ℝ) / 12) *
      Real.sqrt (2 * (n : ℝ) * (p : ℝ)) * sTilde / (n : ℝ)

/-- Nonnegativity of `rankZeroPerturbErr` under nonnegative Taylor coefficients and $\alpha > 0$. -/
lemma rankZeroPerturbErr_nonneg {α C₃ C₄ C₅ C₆ : ℝ} (hα : 0 < α)
    (hC₃ : 0 ≤ C₃) (hC₄ : 0 ≤ C₄) (hC₅ : 0 ≤ C₅) (hC₆ : 0 ≤ C₆) (n p : ℕ) :
    0 ≤ rankZeroPerturbErr α C₃ C₄ C₅ C₆ n p := by
  dsimp only [rankZeroPerturbErr]
  have hc₁ : 0 ≤ gaussScoreC1 α := by rw [gaussScoreC1_def]; positivity
  have hc₂ : 0 ≤ gaussScoreW_const α := (gaussScoreW_const_pos (by linarith)).le
  positivity

private lemma tendsto_rpow_ratio_mul_neg {ι : Type*} {l : Filter ι} {n p : ι → ℕ} {c : ℝ}
    (hn : Tendsto (fun m ↦ (n m : ℝ)) l atTop)
    (hnp : Tendsto (fun m ↦ (n m : ℝ) / (p m : ℝ)) l (𝓝 c)) (hc : 0 < c)
    (A a b e : ℝ) (he : 0 < e) :
    Tendsto (fun m ↦ A * ((n m : ℝ) / (p m : ℝ)) ^ a * ((p m : ℝ) / (n m : ℝ)) ^ b *
      (n m : ℝ) ^ (-e)) l (𝓝 0) := by
  have hpn : Tendsto (fun m ↦ (p m : ℝ) / (n m : ℝ)) l (𝓝 c⁻¹) :=
    (hnp.inv₀ hc.ne').congr fun m ↦ by simp [inv_div]
  have ha : Tendsto (fun m ↦ ((n m : ℝ) / (p m : ℝ)) ^ a) l (𝓝 (c ^ a)) :=
    hnp.rpow_const (Or.inl hc.ne')
  have hb : Tendsto (fun m ↦ ((p m : ℝ) / (n m : ℝ)) ^ b) l (𝓝 (c⁻¹ ^ b)) :=
    hpn.rpow_const (Or.inl (inv_pos.mpr hc).ne')
  have he' : Tendsto (fun m ↦ (n m : ℝ) ^ (-e)) l (𝓝 0) :=
    (tendsto_rpow_neg_atTop he).comp hn
  simpa only [Function.comp_def, mul_zero] using
    (((tendsto_const_nhds (x := A)).mul ha).mul hb).mul he'

/-- Asymptotic vanishing of `rankZeroPerturbErr` as $n \to \infty$ and
$n/p \to c \in (0, \infty)$. -/
lemma tendsto_zero_rankZeroPerturbErr {ι : Type*} {l : Filter ι} {n p : ι → ℕ} {c : ℝ}
    (hn : Tendsto (fun m ↦ (n m : ℝ)) l atTop)
    (hnp : Tendsto (fun m ↦ (n m : ℝ) / (p m : ℝ)) l (𝓝 c)) (hc : 0 < c)
    (α C₃ C₄ C₅ C₆ : ℝ) :
    Tendsto (fun m ↦ rankZeroPerturbErr α C₃ C₄ C₅ C₆ (n m) (p m)) l (𝓝 0) := by
  have hp := tendsto_atTop_of_tendsto_div_nhds_pos hn hnp hc
  let c₁ := gaussScoreC1 α
  let c₂ := gaussScoreW_const α
  let M_W := (1 + 2 / α) * (2 * Real.pi) ^ (-α / 2)
  let K_v := M_W * Real.sqrt (2 / c₂)
  let f1 (m : ι) : ℝ := (c₂ / c₁ ^ 2) * (p m : ℝ) ^ (-(1 : ℝ) / 8)
  let A3 := C₃ * (Real.sqrt c₂ / c₁) ^ 3 * (4 / c₂) * K_v
  let A4 := C₄ * (Real.sqrt c₂ / c₁) ^ 4 * (16 / c₂ ^ 2) * K_v ^ 2
  let A5 := C₅ * (Real.sqrt c₂ / c₁) ^ 5 * (16 / c₂ ^ 2) * K_v ^ 3
  let A6 := C₆ * (Real.sqrt c₂ / c₁) ^ 6 * (16 / c₂ ^ 2) * K_v ^ 4
  let Amvt := 3 * α * (2 * Real.pi) ^ (-α / 2) * Real.sqrt (2 * c₂) / c₁
  let f3 (m : ι) : ℝ :=
    A3 * ((n m : ℝ) / (p m : ℝ)) ^ ((1 : ℝ) / 2) * ((p m : ℝ) / (n m : ℝ)) ^ (0 : ℝ) *
      (n m : ℝ) ^ (-(3 : ℝ) / 8)
  let f4 (m : ι) : ℝ :=
    A4 * ((n m : ℝ) / (p m : ℝ)) ^ (1 : ℝ) * ((p m : ℝ) / (n m : ℝ)) ^ (0 : ℝ) *
      (n m : ℝ) ^ (-(3 : ℝ) / 4)
  let f5 (m : ι) : ℝ :=
    A5 * ((n m : ℝ) / (p m : ℝ)) ^ ((3 : ℝ) / 2) * ((p m : ℝ) / (n m : ℝ)) ^ (0 : ℝ) *
      (n m : ℝ) ^ (-(3 : ℝ) / 4)
  let f6 (m : ι) : ℝ :=
    A6 * ((n m : ℝ) / (p m : ℝ)) ^ (2 : ℝ) * ((p m : ℝ) / (n m : ℝ)) ^ (0 : ℝ) *
      (n m : ℝ) ^ (-(3 : ℝ) / 4)
  let fmvt (m : ι) : ℝ :=
    Amvt * ((n m : ℝ) / (p m : ℝ)) ^ (0 : ℝ) * ((p m : ℝ) / (n m : ℝ)) ^ ((1 : ℝ) / 12) *
      (n m : ℝ) ^ (-(1 : ℝ) / 3)
  have ht1 : Tendsto f1 l (𝓝 0) := by
    simpa only [f1, Function.comp_def, neg_div, mul_zero] using
      (tendsto_const_nhds (x := c₂ / c₁ ^ 2)).mul
        ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp hp)
  have ht3 : Tendsto f3 l (𝓝 0) := by
    simpa only [f3, neg_div] using
      tendsto_rpow_ratio_mul_neg hn hnp hc A3 (1 / 2) 0 (3 / 8) (by norm_num)
  have ht4 : Tendsto f4 l (𝓝 0) := by
    simpa only [f4, neg_div] using
      tendsto_rpow_ratio_mul_neg hn hnp hc A4 1 0 (3 / 4) (by norm_num)
  have ht5 : Tendsto f5 l (𝓝 0) := by
    simpa only [f5, neg_div] using
      tendsto_rpow_ratio_mul_neg hn hnp hc A5 (3 / 2) 0 (3 / 4) (by norm_num)
  have ht6 : Tendsto f6 l (𝓝 0) := by
    simpa only [f6, neg_div] using
      tendsto_rpow_ratio_mul_neg hn hnp hc A6 2 0 (3 / 4) (by norm_num)
  have htmvt : Tendsto fmvt l (𝓝 0) := by
    simpa only [fmvt, neg_div] using
      tendsto_rpow_ratio_mul_neg hn hnp hc Amvt 0 (1 / 12) (1 / 3) (by norm_num)
  have hsum : Tendsto (fun m ↦ f1 m + f3 m + f4 m + f5 m + f6 m + fmvt m) l (𝓝 0) := by
    simpa only [add_zero] using ((((ht1.add ht3).add ht4).add ht5).add ht6).add htmvt
  refine hsum.congr' ?_
  filter_upwards [hn.eventually (eventually_gt_atTop 0), hp.eventually (eventually_gt_atTop 0)]
    with m hnm hpm
  have hpow_np (a b : ℝ) : (n m : ℝ) ^ a * (p m : ℝ) ^ b =
      ((n m : ℝ) / (p m : ℝ)) ^ (-b) * (n m : ℝ) ^ (a + b) := by
    rw [Real.div_rpow hnm.le hpm.le, Real.rpow_neg hnm.le, Real.rpow_neg hpm.le,
      Real.rpow_add hnm]
    field_simp [(Real.rpow_pos_of_pos hnm _).ne', (Real.rpow_pos_of_pos hpm _).ne']
  have hs_eq : Real.sqrt ((n m : ℝ) * c₂) / c₁ =
      (Real.sqrt c₂ / c₁) * (n m : ℝ) ^ ((1 : ℝ) / 2) := by
    rw [Real.sqrt_mul hnm.le, Real.sqrt_eq_rpow]; ring
  have h_pow_id (k : ℕ) (a b : ℝ) :
      ((n m : ℝ) ^ ((1 : ℝ) / 2)) ^ k / (n m : ℝ) * (n m : ℝ) ^ a * (p m : ℝ) ^ b =
        ((n m : ℝ) / (p m : ℝ)) ^ (-b) * (n m : ℝ) ^ ((k : ℝ) / 2 - 1 + a + b) := by
    rw [← Real.rpow_natCast ((n m : ℝ) ^ _) k, ← Real.rpow_mul hnm.le,
      div_eq_mul_inv _ (n m : ℝ), ← Real.rpow_neg_one (n m : ℝ),
      ← Real.rpow_add hnm, ← Real.rpow_add hnm, hpow_np]
    congr 2; ring
  have h3e : f3 m = C₃ * ((Real.sqrt ((n m : ℝ) * c₂) / c₁) ^ 3 / (n m : ℝ)) *
      ((4 / c₂) * (n m : ℝ) ^ (-(3 : ℝ) / 8)) * (K_v * (p m : ℝ) ^ (-(1 : ℝ) / 2)) := by
    have hp3 := h_pow_id 3 (-(3 : ℝ) / 8) (-(1 : ℝ) / 2)
    rw [show ((3 : ℕ) : ℝ) / 2 - 1 + -(3 : ℝ) / 8 + -(1 : ℝ) / 2 = -(3 : ℝ) / 8 by norm_num,
      show -(-(1 : ℝ) / 2) = (1 : ℝ) / 2 by norm_num] at hp3
    calc f3 m = A3 * (((n m : ℝ) / (p m : ℝ)) ^ ((1 : ℝ) / 2) * (n m : ℝ) ^ (-(3 : ℝ) / 8)) := by
          dsimp [f3]; rw [Real.rpow_zero, mul_one]; ring
      _ = A3 * (((n m : ℝ) ^ ((1 : ℝ) / 2)) ^ 3 / (n m : ℝ) *
            (n m : ℝ) ^ (-(3 : ℝ) / 8) * (p m : ℝ) ^ (-(1 : ℝ) / 2)) := by
          rw [← hp3]
      _ = _ := by dsimp [A3]; rw [hs_eq, mul_pow]; ring
  have h4e : f4 m = C₄ * ((Real.sqrt ((n m : ℝ) * c₂) / c₁) ^ 4 / (n m : ℝ)) *
      ((16 / c₂ ^ 2) * (n m : ℝ) ^ (-(3 : ℝ) / 4)) * (K_v ^ 2 * (p m : ℝ) ^ (-1 : ℝ)) := by
    have hp4 := h_pow_id 4 (-(3 : ℝ) / 4) (-1 : ℝ)
    rw [show ((4 : ℕ) : ℝ) / 2 - 1 + -(3 : ℝ) / 4 + (-1 : ℝ) = -(3 : ℝ) / 4 by norm_num,
      show -(-1 : ℝ) = (1 : ℝ) by norm_num] at hp4
    calc f4 m = A4 * (((n m : ℝ) / (p m : ℝ)) ^ (1 : ℝ) * (n m : ℝ) ^ (-(3 : ℝ) / 4)) := by
          dsimp [f4]; rw [Real.rpow_zero, mul_one]; ring
      _ = A4 * (((n m : ℝ) ^ ((1 : ℝ) / 2)) ^ 4 / (n m : ℝ) *
            (n m : ℝ) ^ (-(3 : ℝ) / 4) * (p m : ℝ) ^ (-1 : ℝ)) := by
          rw [← hp4]
      _ = _ := by dsimp [A4]; rw [hs_eq, mul_pow]; ring
  have h5e : f5 m = C₅ * ((Real.sqrt ((n m : ℝ) * c₂) / c₁) ^ 5 / (n m : ℝ)) *
      ((16 / c₂ ^ 2) * (n m : ℝ) ^ (-(3 : ℝ) / 4)) *
      (K_v ^ 3 * (p m : ℝ) ^ (-(3 : ℝ) / 2)) := by
    have hp5 := h_pow_id 5 (-(3 : ℝ) / 4) (-(3 : ℝ) / 2)
    rw [show ((5 : ℕ) : ℝ) / 2 - 1 + -(3 : ℝ) / 4 + -(3 : ℝ) / 2 = -(3 : ℝ) / 4 by norm_num,
      show -(-(3 : ℝ) / 2) = (3 : ℝ) / 2 by norm_num] at hp5
    calc f5 m = A5 * (((n m : ℝ) / (p m : ℝ)) ^ ((3 : ℝ) / 2) * (n m : ℝ) ^ (-(3 : ℝ) / 4)) := by
          dsimp [f5]; rw [Real.rpow_zero, mul_one]; ring
      _ = A5 * (((n m : ℝ) ^ ((1 : ℝ) / 2)) ^ 5 / (n m : ℝ) *
            (n m : ℝ) ^ (-(3 : ℝ) / 4) * (p m : ℝ) ^ (-(3 : ℝ) / 2)) := by
          rw [← hp5]
      _ = _ := by dsimp [A5]; rw [hs_eq, mul_pow]; ring
  have h6e : f6 m = C₆ * ((Real.sqrt ((n m : ℝ) * c₂) / c₁) ^ 6 / (n m : ℝ)) *
      ((16 / c₂ ^ 2) * (n m : ℝ) ^ (-(3 : ℝ) / 4)) * (K_v ^ 4 * (p m : ℝ) ^ (-2 : ℝ)) := by
    have hp6 := h_pow_id 6 (-(3 : ℝ) / 4) (-2 : ℝ)
    rw [show ((6 : ℕ) : ℝ) / 2 - 1 + -(3 : ℝ) / 4 + (-2 : ℝ) = -(3 : ℝ) / 4 by norm_num,
      show -(-2 : ℝ) = (2 : ℝ) by norm_num] at hp6
    calc f6 m = A6 * (((n m : ℝ) / (p m : ℝ)) ^ (2 : ℝ) * (n m : ℝ) ^ (-(3 : ℝ) / 4)) := by
          dsimp [f6]; rw [Real.rpow_zero, mul_one]; ring
      _ = A6 * (((n m : ℝ) ^ ((1 : ℝ) / 2)) ^ 6 / (n m : ℝ) *
            (n m : ℝ) ^ (-(3 : ℝ) / 4) * (p m : ℝ) ^ (-2 : ℝ)) := by
          rw [← hp6]
      _ = _ := by dsimp [A6]; rw [hs_eq, mul_pow]; ring
  have hmvte : fmvt m = 3 * α * (2 * Real.pi) ^ (-α / 2) *
      ((n m : ℝ) * (p m : ℝ)) ^ (-(5 : ℝ) / 12) * Real.sqrt (2 * (n m : ℝ) * (p m : ℝ)) *
      (Real.sqrt ((n m : ℝ) * c₂) / c₁) / (n m : ℝ) := by
    have hrt : Real.sqrt (2 * (n m : ℝ) * (p m : ℝ)) * Real.sqrt ((n m : ℝ) * c₂) =
        Real.sqrt (2 * c₂) * ((n m : ℝ) * (p m : ℝ) ^ ((1 : ℝ) / 2)) := by
      rw [show 2 * (n m : ℝ) * (p m : ℝ) = 2 * ((n m : ℝ) * (p m : ℝ)) by ring,
        Real.sqrt_mul zero_le_two, Real.sqrt_mul hnm.le, Real.sqrt_mul hnm.le,
        Real.sqrt_eq_rpow (p m : ℝ)]
      calc Real.sqrt 2 * (Real.sqrt (n m : ℝ) * (p m : ℝ) ^ ((1 : ℝ) / 2)) *
            (Real.sqrt (n m : ℝ) * Real.sqrt c₂)
          = (Real.sqrt 2 * Real.sqrt c₂) *
              ((Real.sqrt (n m : ℝ) * Real.sqrt (n m : ℝ)) * (p m : ℝ) ^ ((1 : ℝ) / 2)) := by ring
        _ = Real.sqrt (2 * c₂) * ((n m : ℝ) * (p m : ℝ) ^ ((1 : ℝ) / 2)) := by
            rw [Real.sqrt_mul zero_le_two, Real.mul_self_sqrt hnm.le]
    have hnp_c : ((n m : ℝ) ^ (-(5 : ℝ) / 12) * (p m : ℝ) ^ (-(5 : ℝ) / 12)) *
        (Real.sqrt (2 * c₂) * ((n m : ℝ) * (p m : ℝ) ^ ((1 : ℝ) / 2)) / c₁) / (n m : ℝ) =
        (Real.sqrt (2 * c₂) / c₁) *
          ((p m : ℝ) ^ ((1 : ℝ) / 12) / (n m : ℝ) ^ ((1 : ℝ) / 12)) *
          (n m : ℝ) ^ (-(1 : ℝ) / 3) := by
      rw [show (n m : ℝ) ^ (-(5 : ℝ) / 12) * (p m : ℝ) ^ (-(5 : ℝ) / 12) *
            (Real.sqrt (2 * c₂) * ((n m : ℝ) * (p m : ℝ) ^ ((1 : ℝ) / 2)) / c₁) / (n m : ℝ) =
            (Real.sqrt (2 * c₂) / c₁) * ((n m : ℝ) / (n m : ℝ)) *
              ((p m : ℝ) ^ (-(5 : ℝ) / 12) * (p m : ℝ) ^ ((1 : ℝ) / 2)) *
              (n m : ℝ) ^ (-(5 : ℝ) / 12) by ring,
        div_self hnm.ne', mul_one, ← Real.rpow_add hpm]
      have he1 : -(5 : ℝ) / 12 + 1 / 2 = (1 : ℝ) / 12 := by norm_num
      have he2 : (n m : ℝ) ^ (-(5 : ℝ) / 12) =
          ((n m : ℝ) ^ ((1 : ℝ) / 12))⁻¹ * (n m : ℝ) ^ (-(1 : ℝ) / 3) := by
        rw [← Real.rpow_neg hnm.le, ← Real.rpow_add hnm]; congr 1; norm_num
      rw [he1, he2]; ring
    calc fmvt m = 3 * α * (2 * Real.pi) ^ (-α / 2) * ((Real.sqrt (2 * c₂) / c₁) *
          ((p m : ℝ) ^ ((1 : ℝ) / 12) / (n m : ℝ) ^ ((1 : ℝ) / 12)) *
          (n m : ℝ) ^ (-(1 : ℝ) / 3)) := by
          dsimp [fmvt, Amvt]; rw [Real.rpow_zero, mul_one, Real.div_rpow hpm.le hnm.le]; ring
      _ = 3 * α * (2 * Real.pi) ^ (-α / 2) *
            (((n m : ℝ) ^ (-(5 : ℝ) / 12) * (p m : ℝ) ^ (-(5 : ℝ) / 12)) *
              (Real.sqrt (2 * c₂) * ((n m : ℝ) * (p m : ℝ) ^ ((1 : ℝ) / 2)) / c₁) /
              (n m : ℝ)) := by
          rw [hnp_c]
      _ = _ := by
          rw [← hrt, Real.mul_rpow hnm.le hpm.le]; ring
  rw [rankZeroPerturbErr, ← h3e, ← h4e, ← h5e, ← h6e, ← hmvte]

/-- Deterministic rank-one vs rank-zero Gaussian DICMR comparison on any good noise matrix $E$
satisfying the energy, fourth-moment, quadratic score, and penalty-gap conditions. -/
lemma dicmrNormal_rank1_lt_rank0_of_good
    {n p : ℕ} (hn4 : 4 ≤ n) (hp : p ≠ 0) {α σ₀ δ C₃ C₄ C₅ C₆ : ℝ}
    (hα : 0 < α) (hσ₀ : 0 < σ₀)
    (hC₃ : 0 ≤ C₃) (hC₄ : 0 ≤ C₄) (hC₅ : 0 ≤ C₅) (hC₆ : 0 ≤ C₆)
    (hcubic : ∀ z ε : ℝ,
      α * gaussScoreW α z * ε + (gaussScoreQ α z - (α / 2) * gaussScoreC1 α) * ε ^ 2 -
        (C₃ * |ε| ^ 3 + C₄ * ε ^ 4 + C₅ * |ε| ^ 5 + C₆ * ε ^ 6) ≤
      (gaussianPDFReal 0 1 (z - ε)) ^ α - (gaussianPDFReal 0 1 z) ^ α)
    (E : Fin n → Fin p → ℝ) (θ₀ : NoisyCompactSVD n p 0) (θ₁ : NoisyCompactSVD n p 1)
    (hθ₀_pos : 0 < θ₀.sigma)
    (hθ₁_opt : ∀ θ : NoisyCompactSVD n p 1, θ.U.IsOrthonormalCols → θ.V.IsOrthonormalCols →
      (1 / 2 : ℝ) * σ₀ ≤ θ.sigma → θ.sigma ≤ 2 * σ₀ →
      |θ.s 0| ≤ ((n : ℝ) * (p : ℝ)) ^ ((3 : ℝ) / 8) * σ₀ →
      dpdObjective (gaussianPDFReal 0 1) α θ₁ (Matrix.of fun i j ↦ σ₀ * E i j) ≤
        dpdObjective (gaussianPDFReal 0 1) α θ (Matrix.of fun i j ↦ σ₀ * E i j))
    (hθ₀_box : (1 / 2 : ℝ) * σ₀ ≤ θ₀.sigma ∧ θ₀.sigma ≤ 2 * σ₀)
    (hs_box : 2 * (Real.sqrt ((n : ℝ) * gaussScoreW_const α) / gaussScoreC1 α) ≤
      ((n : ℝ) * (p : ℝ)) ^ ((3 : ℝ) / 8))
    (hr₀_diff : |σ₀ / θ₀.sigma - 1| ≤ ((n : ℝ) * (p : ℝ)) ^ (-(5 : ℝ) / 12))
    (hr₀_a : 0 ≤ (σ₀ / θ₀.sigma) ^ α)
    (hSv : (1 / 2 : ℝ) * (p : ℝ) * gaussScoreW_const α ≤ rowZeroEnergy α E)
    (hSy_lo : (1 / 4 : ℝ) * (n : ℝ) * gaussScoreW_const α ≤ rowScoreEnergy α E)
    (hSy_rt : 1 - δ / 2 ≤ Real.sqrt (rowScoreEnergy α E / ((n : ℝ) * gaussScoreW_const α)))
    (hy4 : ∑ i : Fin n, (rowScoreY α E i) ^ 4 ≤ (n : ℝ) ^ ((5 : ℝ) / 4))
    (hE2 : ∑ i : Fin n, ∑ j : Fin p, (E i j) ^ 2 ≤ 2 * ((n : ℝ) * (p : ℝ)))
    (hQ : ∀ i : Fin n, i.1 ≠ 0 →
      |∑ j : Fin p, gaussScoreQ α (E i j) * (rowZeroUnitV α E j) ^ 2| < (p : ℝ) ^ (-(1 : ℝ) / 8))
    (hθ₁_pos : 0 < θ₁.sigma)
    (hgap_det : ((n : ℝ) + (p : ℝ)) / (2 * (n : ℝ)) * (σ₀ / θ₁.sigma) ^ α *
        (gaussScoreW_const α / gaussScoreC1 α) <
      (1 + 1 / α) * (σ₀ / θ₀.sigma) ^ α *
        ((α * gaussScoreW_const α / gaussScoreC1 α) * (1 - δ / 2) -
          (α / 2) * (gaussScoreW_const α / gaussScoreC1 α) -
          rankZeroPerturbErr α C₃ C₄ C₅ C₆ n p)) :
    dicmrNormal α θ₁ (Matrix.of fun i j ↦ σ₀ * E i j) <
      dicmrNormal α θ₀ (Matrix.of fun i j ↦ σ₀ * E i j) := by
  have hn0 : n ≠ 0 := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp)
  have h1a : 0 < 1 + 1 / α := by positivity
  let c₁ := gaussScoreC1 α
  let c₂ := gaussScoreW_const α
  have hc₁ : 0 < c₁ := by dsimp [c₁]; rw [gaussScoreC1_def]; positivity
  have hc₂ : 0 < c₂ := gaussScoreW_const_pos (by linarith : -1 / 2 < α)
  let sTilde := Real.sqrt ((n : ℝ) * c₂) / c₁
  have hsTilde : 0 ≤ sTilde := by positivity
  let u := rowScoreUnitU α E
  let v := rowZeroUnitV α E
  let theta1 : NoisyCompactSVD n p 1 :=
    ⟨⟨rowScoreMatU α E, fun _ ↦ θ₀.sigma * sTilde, rowZeroMatV α E⟩, θ₀.sigma⟩
  have hsTilde_box : |theta1.s 0| ≤ ((n : ℝ) * (p : ℝ)) ^ ((3 : ℝ) / 8) * σ₀ := by
    dsimp only [theta1]; rw [abs_mul, abs_of_pos hθ₀_pos, abs_of_nonneg hsTilde]
    calc θ₀.sigma * sTilde ≤ (2 * σ₀) * sTilde := mul_le_mul_of_nonneg_right hθ₀_box.2 hsTilde
      _ = (2 * sTilde) * σ₀ := by ring
      _ ≤ ((n : ℝ) * (p : ℝ)) ^ ((3 : ℝ) / 8) * σ₀ := mul_le_mul_of_nonneg_right hs_box hσ₀.le
  have hopt := hθ₁_opt theta1 (rowScoreMatU_isOrthonormalCols hn0 α E)
    (rowZeroMatV_isOrthonormalCols hp α E) hθ₀_box.1 hθ₀_box.2 hsTilde_box
  let X := Matrix.of fun i j ↦ σ₀ * E i j
  let r₀ := σ₀ / θ₀.sigma
  let r₁ := σ₀ / θ₁.sigma
  let ε : Fin n → Fin p → ℝ := fun i j ↦ sTilde * u i * v j
  have hX_diff : (p : ℝ) * σ₀ ^ α * (dpdObjective (gaussianPDFReal 0 1) α θ₀ X -
      dpdObjective (gaussianPDFReal 0 1) α theta1 X) =
      (1 + 1 / α) * r₀ ^ α * ((1 / (n : ℝ)) * ∑ i : Fin n, ∑ j : Fin p,
        ((gaussianPDFReal 0 1 (r₀ * E i j - ε i j)) ^ α -
          (gaussianPDFReal 0 1 (r₀ * E i j)) ^ α)) := by
    rw [dpdObjective_eq_sub_avg hn0 hp (gaussianPDFReal 0 1) α θ₀ X,
      dpdObjective_eq_sub_avg hn0 hp (gaussianPDFReal 0 1) α theta1 X]
    have hpow : σ₀ ^ α * θ₀.sigma ^ (-α) = r₀ ^ α := by
      rw [Real.rpow_neg hθ₀_pos.le, ← div_eq_mul_inv, Real.div_rpow hσ₀.le hθ₀_pos.le]
    have hterm (i : Fin n) (j : Fin p) :
        theta1.sigma ^ (-α) *
            (gaussianPDFReal 0 1 (|(X i j - theta1.eval i j) / theta1.sigma|)) ^ α -
          θ₀.sigma ^ (-α) * (gaussianPDFReal 0 1 (|(X i j - θ₀.eval i j) / θ₀.sigma|)) ^ α =
        θ₀.sigma ^ (-α) * ((gaussianPDFReal 0 1 (r₀ * E i j - ε i j)) ^ α -
          (gaussianPDFReal 0 1 (r₀ * E i j)) ^ α) := by
      rw [gaussianPDFReal_zero_one_abs, gaussianPDFReal_zero_one_abs, NoisyCompactSVD.eval_zero,
        Matrix.zero_apply, sub_zero, NoisyCompactSVD.eval_one_apply]
      dsimp only [theta1, X]
      rw [Matrix.of_apply, rowScoreMatU_apply, rowZeroMatV_apply]
      rw [show (σ₀ * E i j - θ₀.sigma * sTilde * rowScoreUnitU α E i * rowZeroUnitV α E j) /
            θ₀.sigma = r₀ * E i j - ε i j by
          dsimp [r₀, ε, u, v]; field_simp [hθ₀_pos.ne'],
        show σ₀ * E i j / θ₀.sigma = r₀ * E i j by dsimp [r₀]; ring]
      ring
    have hsum_sub :
        (∑ i : Fin n, ∑ j : Fin p, theta1.sigma ^ (-α) *
            (gaussianPDFReal 0 1 (|(X i j - theta1.eval i j) / theta1.sigma|)) ^ α) -
          (∑ i : Fin n, ∑ j : Fin p, θ₀.sigma ^ (-α) *
            (gaussianPDFReal 0 1 (|(X i j - θ₀.eval i j) / θ₀.sigma|)) ^ α) =
        ∑ i : Fin n, ∑ j : Fin p,
          (theta1.sigma ^ (-α) *
              (gaussianPDFReal 0 1 (|(X i j - theta1.eval i j) / theta1.sigma|)) ^ α -
            θ₀.sigma ^ (-α) *
              (gaussianPDFReal 0 1 (|(X i j - θ₀.eval i j) / θ₀.sigma|)) ^ α) := by
      rw [← Finset.sum_sub_distrib]
      congr 1; ext i; rw [← Finset.sum_sub_distrib]
    calc (p : ℝ) * σ₀ ^ α *
          ((θ₀.sigma ^ (-α) * densityPowerIntegral (gaussianPDFReal 0 1) α -
            (1 + 1 / α) * (1 / ((n : ℝ) * (p : ℝ))) * ∑ i : Fin n, ∑ j : Fin p,
              θ₀.sigma ^ (-α) *
                (gaussianPDFReal 0 1 (|(X i j - θ₀.eval i j) / θ₀.sigma|)) ^ α) -
           (theta1.sigma ^ (-α) * densityPowerIntegral (gaussianPDFReal 0 1) α -
            (1 + 1 / α) * (1 / ((n : ℝ) * (p : ℝ))) * ∑ i : Fin n, ∑ j : Fin p,
              theta1.sigma ^ (-α) *
                (gaussianPDFReal 0 1 (|(X i j - theta1.eval i j) / theta1.sigma|)) ^ α))
        = (p : ℝ) * σ₀ ^ α * ((1 + 1 / α) * (1 / ((n : ℝ) * (p : ℝ))) *
            ((∑ i : Fin n, ∑ j : Fin p,
              theta1.sigma ^ (-α) *
                (gaussianPDFReal 0 1 (|(X i j - theta1.eval i j) / theta1.sigma|)) ^ α) -
            (∑ i : Fin n, ∑ j : Fin p,
              θ₀.sigma ^ (-α) *
                (gaussianPDFReal 0 1 (|(X i j - θ₀.eval i j) / θ₀.sigma|)) ^ α))) := by
          dsimp only [theta1]; ring
      _ = (p : ℝ) * σ₀ ^ α * ((1 + 1 / α) * (1 / ((n : ℝ) * (p : ℝ))) *
            ∑ i : Fin n, ∑ j : Fin p,
              (theta1.sigma ^ (-α) *
                  (gaussianPDFReal 0 1 (|(X i j - theta1.eval i j) / theta1.sigma|)) ^ α -
                θ₀.sigma ^ (-α) *
                  (gaussianPDFReal 0 1 (|(X i j - θ₀.eval i j) / θ₀.sigma|)) ^ α)) := by
          rw [hsum_sub]
      _ = (1 + 1 / α) * (σ₀ ^ α * θ₀.sigma ^ (-α)) * ((1 / (n : ℝ)) *
            ∑ i : Fin n, ∑ j : Fin p, ((gaussianPDFReal 0 1 (r₀ * E i j - ε i j)) ^ α -
              (gaussianPDFReal 0 1 (r₀ * E i j)) ^ α)) := by
          simp_rw [hterm, ← Finset.mul_sum]; field_simp [hn_pos.ne', hp_pos.ne']
      _ = _ := by rw [hpow]
  have hmvt_sum : (1 / (n : ℝ)) * ∑ i : Fin n, ∑ j : Fin p,
      |((gaussianPDFReal 0 1 (r₀ * E i j - ε i j)) ^ α - (gaussianPDFReal 0 1 (r₀ * E i j)) ^ α) -
        ((gaussianPDFReal 0 1 (E i j - ε i j)) ^ α - (gaussianPDFReal 0 1 (E i j)) ^ α)| ≤
      3 * α * (2 * Real.pi) ^ (-α / 2) * ((n : ℝ) * (p : ℝ)) ^ (-(5 : ℝ) / 12) *
        Real.sqrt (2 * (n : ℝ) * (p : ℝ)) * sTilde / (n : ℝ) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n × Fin p))
      (fun idx ↦ |E idx.1 idx.2|) (fun idx ↦ |ε idx.1 idx.2|)
    rw [show (Finset.univ : Finset (Fin n × Fin p)) = Finset.univ ×ˢ Finset.univ from
      Finset.univ_product_univ.symm] at hcs
    simp_rw [Finset.sum_product, sq_abs] at hcs
    have hε2 : ∑ i : Fin n, ∑ j : Fin p, (ε i j) ^ 2 = sTilde ^ 2 := by
      have hf : ∑ i : Fin n, ∑ j : Fin p, (ε i j) ^ 2 =
          sTilde ^ 2 * (∑ i : Fin n, (u i) ^ 2) * (∑ j : Fin p, (v j) ^ 2) := by
        dsimp [ε]; simp_rw [mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]
        rw [← Finset.mul_sum]
      rw [hf, sum_sq_rowScoreUnitU hn0 α E, sum_sq_rowZeroUnitV hp α E, mul_one, mul_one]
    have hcs_rt := Real.sqrt_le_sqrt hcs
    rw [Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity),
      Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      hε2, Real.sqrt_sq hsTilde] at hcs_rt
    have hsum_bd : ∑ i : Fin n, ∑ j : Fin p, |E i j| * |ε i j| ≤
        Real.sqrt (2 * (n : ℝ) * (p : ℝ)) * sTilde :=
      hcs_rt.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith :
        ∑ i, ∑ j, (E i j) ^ 2 ≤ 2 * (n : ℝ) * (p : ℝ))) hsTilde)
    have hpt (i : Fin n) (j : Fin p) :
        |((gaussianPDFReal 0 1 (r₀ * E i j - ε i j)) ^ α -
            (gaussianPDFReal 0 1 (r₀ * E i j)) ^ α) -
          ((gaussianPDFReal 0 1 (E i j - ε i j)) ^ α - (gaussianPDFReal 0 1 (E i j)) ^ α)| ≤
        3 * α * (2 * Real.pi) ^ (-α / 2) * ((n : ℝ) * (p : ℝ)) ^ (-(5 : ℝ) / 12) *
          (|E i j| * |ε i j|) :=
      (abs_gauss_shift_rpow_diff_sub_one_le hα r₀ (E i j) (ε i j)).trans (by
        rw [show 3 * α * (2 * Real.pi) ^ (-α / 2) * |r₀ - 1| * |E i j| * |ε i j| =
          (3 * α * (2 * Real.pi) ^ (-α / 2) * (|E i j| * |ε i j|)) * |r₀ - 1| by ring]
        exact (mul_le_mul_of_nonneg_left hr₀_diff (by positivity)).trans_eq (by ring))
    calc (1 / (n : ℝ)) * ∑ i : Fin n, ∑ j : Fin p,
          |((gaussianPDFReal 0 1 (r₀ * E i j - ε i j)) ^ α -
              (gaussianPDFReal 0 1 (r₀ * E i j)) ^ α) -
            ((gaussianPDFReal 0 1 (E i j - ε i j)) ^ α - (gaussianPDFReal 0 1 (E i j)) ^ α)|
        ≤ (1 / (n : ℝ)) * (3 * α * (2 * Real.pi) ^ (-α / 2) *
            ((n : ℝ) * (p : ℝ)) ^ (-(5 : ℝ) / 12) *
            ∑ i : Fin n, ∑ j : Fin p, |E i j| * |ε i j|) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j _ ↦ hpt i j
      _ ≤ (1 / (n : ℝ)) * (3 * α * (2 * Real.pi) ^ (-α / 2) *
            ((n : ℝ) * (p : ℝ)) ^ (-(5 : ℝ) / 12) * (Real.sqrt (2 * (n : ℝ) * (p : ℝ)) * sTilde)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_bd (by positivity))
            (by positivity)
      _ = _ := by ring
  have hSy_pos : 0 < rowScoreEnergy α E := lt_of_lt_of_le (by positivity) hSy_lo
  have hlin_sum : (1 / (n : ℝ)) * ∑ i : Fin n, ∑ j : Fin p, α * gaussScoreW α (E i j) * ε i j =
      (α * c₂ / c₁) * Real.sqrt (rowScoreEnergy α E / ((n : ℝ) * c₂)) := by
    have hpull : ∑ i : Fin n, ∑ j : Fin p, α * gaussScoreW α (E i j) * ε i j =
        (α * sTilde) * ∑ i : Fin n, ∑ j : Fin p, gaussScoreW α (E i j) * u i * v j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by dsimp [ε]; ring
    rw [hpull, sum_gaussScoreW_mul_rowScoreUnitU_mul_rowZeroUnitV α E hSy_pos]
    dsimp [sTilde]
    rw [Real.sqrt_div hSy_pos.le, Real.sqrt_mul hn_pos.le]
    have hrt_n : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
    have hrt_c : Real.sqrt c₂ ≠ 0 := (Real.sqrt_pos.mpr hc₂).ne'
    calc (1 / (n : ℝ)) * (α * (Real.sqrt (n : ℝ) * Real.sqrt c₂ / c₁) *
          Real.sqrt (rowScoreEnergy α E))
        = (α / c₁) * ((Real.sqrt (n : ℝ) * Real.sqrt c₂) / (n : ℝ)) *
            Real.sqrt (rowScoreEnergy α E) := by ring
      _ = (α / c₁) * (c₂ / (Real.sqrt (n : ℝ) * Real.sqrt c₂)) *
            Real.sqrt (rowScoreEnergy α E) := by
          have h1 : Real.sqrt (n : ℝ) * Real.sqrt c₂ / (n : ℝ) =
              c₂ / (Real.sqrt (n : ℝ) * Real.sqrt c₂) := by
            rw [div_eq_div_iff hn_pos.ne' (mul_ne_zero hrt_n hrt_c)]
            calc (Real.sqrt (n : ℝ) * Real.sqrt c₂) * (Real.sqrt (n : ℝ) * Real.sqrt c₂)
                = (Real.sqrt c₂ * Real.sqrt c₂) * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by
                  ring
              _ = c₂ * (n : ℝ) := by
                  rw [Real.mul_self_sqrt hc₂.le, Real.mul_self_sqrt hn_pos.le]
          rw [h1]
      _ = (α * c₂ / c₁) * (Real.sqrt (rowScoreEnergy α E) /
            (Real.sqrt (n : ℝ) * Real.sqrt c₂)) := by ring
  have hquad_main :
      (1 / (n : ℝ)) * ∑ i : Fin n, ∑ j : Fin p, (-(α / 2) * c₁) * (ε i j) ^ 2 =
        -(α / 2) * (c₂ / c₁) := by
    have hpull : ∑ i : Fin n, ∑ j : Fin p, (-(α / 2) * c₁) * (ε i j) ^ 2 =
        -(α / 2) * c₁ * sTilde ^ 2 * (∑ i : Fin n, (u i) ^ 2) * (∑ j : Fin p, (v j) ^ 2) := by
      calc ∑ i : Fin n, ∑ j : Fin p, (-(α / 2) * c₁) * (ε i j) ^ 2
          = ∑ i : Fin n, (-(α / 2) * c₁ * sTilde ^ 2 * (u i) ^ 2) *
              ∑ j : Fin p, (v j) ^ 2 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
            dsimp [ε]; ring
        _ = -(α / 2) * c₁ * sTilde ^ 2 * (∑ i : Fin n, (u i) ^ 2) *
              (∑ j : Fin p, (v j) ^ 2) := by
            rw [← Finset.sum_mul, ← Finset.mul_sum]
    rw [hpull, sum_sq_rowScoreUnitU hn0 α E, sum_sq_rowZeroUnitV hp α E, mul_one, mul_one]
    dsimp [sTilde]
    rw [div_pow, Real.sq_sqrt (by positivity)]; field_simp [hn_pos.ne', hc₁.ne']
  have hquad_q : |(1 / (n : ℝ)) * ∑ i : Fin n, ∑ j : Fin p, gaussScoreQ α (E i j) * (ε i j) ^ 2| ≤
      (c₂ / c₁ ^ 2) * (p : ℝ) ^ (-(1 : ℝ) / 8) := by
    have hpull : ∑ i : Fin n, ∑ j : Fin p, gaussScoreQ α (E i j) * (ε i j) ^ 2 =
        sTilde ^ 2 * ∑ i : Fin n, (u i) ^ 2 * ∑ j : Fin p, gaussScoreQ α (E i j) * (v j) ^ 2 := by
      symm; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp [ε]; ring
    have hinner (i : Fin n) : |(u i) ^ 2 * ∑ j : Fin p, gaussScoreQ α (E i j) * (v j) ^ 2| ≤
        (u i) ^ 2 * (p : ℝ) ^ (-(1 : ℝ) / 8) := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
      by_cases hi0 : i.1 = 0
      · dsimp [u]; rw [rowScoreUnitU_zero_of_pos α E hSy_pos hi0]; norm_num
      · exact mul_le_mul_of_nonneg_left (hQ i hi0).le (sq_nonneg _)
    have hsum_i : |∑ i : Fin n, (u i) ^ 2 * ∑ j : Fin p, gaussScoreQ α (E i j) * (v j) ^ 2| ≤
        (p : ℝ) ^ (-(1 : ℝ) / 8) :=
      ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ hinner i)).trans_eq
        (by rw [← Finset.sum_mul, sum_sq_rowScoreUnitU hn0 α E, one_mul])
    rw [hpull, ← mul_assoc, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / (n : ℝ) * sTilde ^ 2)]
    refine (mul_le_mul_of_nonneg_left hsum_i (by positivity)).trans_eq ?_
    dsimp [sTilde]; rw [div_pow, Real.sq_sqrt (by positivity)]
    field_simp [hn_pos.ne', hc₁.ne']
  obtain ⟨hv3, hv4, hv5, hv6⟩ := sum_v_pows_le (by omega) hp hα E hSv
  obtain ⟨hu3, hu4, hu5, hu6⟩ := sum_u_pows_le hn4 hα E hSy_lo hy4
  have hcubic_sum : (1 / (n : ℝ)) * ∑ i : Fin n, ∑ j : Fin p,
      ((gaussianPDFReal 0 1 (E i j - ε i j)) ^ α - (gaussianPDFReal 0 1 (E i j)) ^ α) ≥
      (α * c₂ / c₁) * Real.sqrt (rowScoreEnergy α E / ((n : ℝ) * c₂)) -
        (α / 2) * (c₂ / c₁) -
        (rankZeroPerturbErr α C₃ C₄ C₅ C₆ n p -
          3 * α * (2 * Real.pi) ^ (-α / 2) * ((n : ℝ) * (p : ℝ)) ^ (-(5 : ℝ) / 12) *
            Real.sqrt (2 * (n : ℝ) * (p : ℝ)) * sTilde / (n : ℝ)) := by
    have hsum_le : (1 / (n : ℝ)) * ∑ i : Fin n, ∑ j : Fin p,
        (α * gaussScoreW α (E i j) * ε i j +
          (gaussScoreQ α (E i j) - (α / 2) * c₁) * (ε i j) ^ 2 -
          (C₃ * |ε i j| ^ 3 + C₄ * (ε i j) ^ 4 + C₅ * |ε i j| ^ 5 + C₆ * (ε i j) ^ 6)) ≤
        (1 / (n : ℝ)) * ∑ i : Fin n, ∑ j : Fin p,
          ((gaussianPDFReal 0 1 (E i j - ε i j)) ^ α - (gaussianPDFReal 0 1 (E i j)) ^ α) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
        hcubic (E i j) (ε i j)) (by positivity)
    have hp3 : (1 / (n : ℝ)) * ∑ i : Fin n, ∑ j : Fin p, C₃ * |ε i j| ^ 3 ≤
        C₃ * (sTilde ^ 3 / (n : ℝ)) * ((4 / c₂) * (n : ℝ) ^ (-(3 : ℝ) / 8)) *
          ((1 + 2 / α) * (2 * Real.pi) ^ (-α / 2) * Real.sqrt (2 / c₂) *
            (p : ℝ) ^ (-(1 : ℝ) / 2)) := by
      have hpull : (1 / (n : ℝ)) * ∑ i : Fin n, ∑ j : Fin p, C₃ * |ε i j| ^ 3 =
          C₃ * (sTilde ^ 3 / (n : ℝ)) * (∑ i : Fin n, |u i| ^ 3) * (∑ j : Fin p, |v j| ^ 3) := by
        calc (1 / (n : ℝ)) * ∑ i : Fin n, ∑ j : Fin p, C₃ * |ε i j| ^ 3
            = (1 / (n : ℝ)) * ∑ i : Fin n,
                (C₃ * sTilde ^ 3 * |u i| ^ 3) * ∑ j : Fin p, |v j| ^ 3 := by
              congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
              dsimp [ε]; rw [abs_mul, abs_mul, abs_of_nonneg hsTilde, mul_pow, mul_pow]; ring
          _ = C₃ * (sTilde ^ 3 / (n : ℝ)) * (∑ i : Fin n, |u i| ^ 3) *
                (∑ j : Fin p, |v j| ^ 3) := by
              rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
      rw [hpull]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hu3 (by positivity)) hv3
        (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
    have hp4 : (1 / (n : ℝ)) * ∑ i : Fin n, ∑ j : Fin p, C₄ * (ε i j) ^ 4 ≤
        C₄ * (sTilde ^ 4 / (n : ℝ)) * ((16 / c₂ ^ 2) * (n : ℝ) ^ (-(3 : ℝ) / 4)) *
          (((1 + 2 / α) * (2 * Real.pi) ^ (-α / 2) * Real.sqrt (2 / c₂)) ^ 2 *
            (p : ℝ) ^ (-1 : ℝ)) := by
      have hpull : (1 / (n : ℝ)) * ∑ i : Fin n, ∑ j : Fin p, C₄ * (ε i j) ^ 4 =
          C₄ * (sTilde ^ 4 / (n : ℝ)) * (∑ i : Fin n, (u i) ^ 4) * (∑ j : Fin p, (v j) ^ 4) := by
        calc (1 / (n : ℝ)) * ∑ i : Fin n, ∑ j : Fin p, C₄ * (ε i j) ^ 4
            = (1 / (n : ℝ)) * ∑ i : Fin n,
                (C₄ * sTilde ^ 4 * (u i) ^ 4) * ∑ j : Fin p, (v j) ^ 4 := by
              congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
              dsimp [ε]; ring
          _ = C₄ * (sTilde ^ 4 / (n : ℝ)) * (∑ i : Fin n, (u i) ^ 4) *
                (∑ j : Fin p, (v j) ^ 4) := by
              rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
      rw [hpull]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hu4 (by positivity)) hv4
        (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
    have hp5 : (1 / (n : ℝ)) * ∑ i : Fin n, ∑ j : Fin p, C₅ * |ε i j| ^ 5 ≤
        C₅ * (sTilde ^ 5 / (n : ℝ)) * ((16 / c₂ ^ 2) * (n : ℝ) ^ (-(3 : ℝ) / 4)) *
          (((1 + 2 / α) * (2 * Real.pi) ^ (-α / 2) * Real.sqrt (2 / c₂)) ^ 3 *
            (p : ℝ) ^ (-(3 : ℝ) / 2)) := by
      have hpull : (1 / (n : ℝ)) * ∑ i : Fin n, ∑ j : Fin p, C₅ * |ε i j| ^ 5 =
          C₅ * (sTilde ^ 5 / (n : ℝ)) * (∑ i : Fin n, |u i| ^ 5) * (∑ j : Fin p, |v j| ^ 5) := by
        calc (1 / (n : ℝ)) * ∑ i : Fin n, ∑ j : Fin p, C₅ * |ε i j| ^ 5
            = (1 / (n : ℝ)) * ∑ i : Fin n,
                (C₅ * sTilde ^ 5 * |u i| ^ 5) * ∑ j : Fin p, |v j| ^ 5 := by
              congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
              dsimp [ε]; rw [abs_mul, abs_mul, abs_of_nonneg hsTilde, mul_pow, mul_pow]; ring
          _ = C₅ * (sTilde ^ 5 / (n : ℝ)) * (∑ i : Fin n, |u i| ^ 5) *
                (∑ j : Fin p, |v j| ^ 5) := by
              rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
      rw [hpull]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hu5 (by positivity)) hv5
        (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
    have hp6 : (1 / (n : ℝ)) * ∑ i : Fin n, ∑ j : Fin p, C₆ * (ε i j) ^ 6 ≤
        C₆ * (sTilde ^ 6 / (n : ℝ)) * ((16 / c₂ ^ 2) * (n : ℝ) ^ (-(3 : ℝ) / 4)) *
          (((1 + 2 / α) * (2 * Real.pi) ^ (-α / 2) * Real.sqrt (2 / c₂)) ^ 4 *
            (p : ℝ) ^ (-2 : ℝ)) := by
      have hpull : (1 / (n : ℝ)) * ∑ i : Fin n, ∑ j : Fin p, C₆ * (ε i j) ^ 6 =
          C₆ * (sTilde ^ 6 / (n : ℝ)) * (∑ i : Fin n, (u i) ^ 6) * (∑ j : Fin p, (v j) ^ 6) := by
        calc (1 / (n : ℝ)) * ∑ i : Fin n, ∑ j : Fin p, C₆ * (ε i j) ^ 6
            = (1 / (n : ℝ)) * ∑ i : Fin n,
                (C₆ * sTilde ^ 6 * (u i) ^ 6) * ∑ j : Fin p, (v j) ^ 6 := by
              congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
              dsimp [ε]; ring
          _ = C₆ * (sTilde ^ 6 / (n : ℝ)) * (∑ i : Fin n, (u i) ^ 6) *
                (∑ j : Fin p, (v j) ^ 6) := by
              rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
      rw [hpull]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hu6 (by positivity)) hv6
        (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
    have hsplit_sum :
        (1 / (n : ℝ)) * ∑ i : Fin n, ∑ j : Fin p,
          (α * gaussScoreW α (E i j) * ε i j +
            (gaussScoreQ α (E i j) - (α / 2) * c₁) * (ε i j) ^ 2 -
            (C₃ * |ε i j| ^ 3 + C₄ * (ε i j) ^ 4 + C₅ * |ε i j| ^ 5 + C₆ * (ε i j) ^ 6)) =
        (1 / (n : ℝ)) * ∑ i : Fin n, ∑ j : Fin p, α * gaussScoreW α (E i j) * ε i j +
        (1 / (n : ℝ)) * ∑ i : Fin n, ∑ j : Fin p, gaussScoreQ α (E i j) * (ε i j) ^ 2 +
        (1 / (n : ℝ)) * ∑ i : Fin n, ∑ j : Fin p, (-(α / 2) * c₁) * (ε i j) ^ 2 -
        (1 / (n : ℝ)) * ∑ i : Fin n, ∑ j : Fin p, C₃ * |ε i j| ^ 3 -
        (1 / (n : ℝ)) * ∑ i : Fin n, ∑ j : Fin p, C₄ * (ε i j) ^ 4 -
        (1 / (n : ℝ)) * ∑ i : Fin n, ∑ j : Fin p, C₅ * |ε i j| ^ 5 -
        (1 / (n : ℝ)) * ∑ i : Fin n, ∑ j : Fin p, C₆ * (ε i j) ^ 6 := by
      simp only [sub_eq_add_neg, add_mul, neg_mul, Finset.sum_add_distrib, Finset.sum_neg_distrib,
        mul_add, mul_neg]
      ring
    rw [hsplit_sum] at hsum_le
    have hq_neg := neg_le_of_abs_le hquad_q
    have hrpe : rankZeroPerturbErr α C₃ C₄ C₅ C₆ n p =
        (c₂ / c₁ ^ 2) * (p : ℝ) ^ (-(1 : ℝ) / 8) +
        C₃ * (sTilde ^ 3 / (n : ℝ)) * ((4 / c₂) * (n : ℝ) ^ (-(3 : ℝ) / 8)) *
          ((1 + 2 / α) * (2 * Real.pi) ^ (-α / 2) * Real.sqrt (2 / c₂) *
            (p : ℝ) ^ (-(1 : ℝ) / 2)) +
        C₄ * (sTilde ^ 4 / (n : ℝ)) * ((16 / c₂ ^ 2) * (n : ℝ) ^ (-(3 : ℝ) / 4)) *
          (((1 + 2 / α) * (2 * Real.pi) ^ (-α / 2) * Real.sqrt (2 / c₂)) ^ 2 *
            (p : ℝ) ^ (-1 : ℝ)) +
        C₅ * (sTilde ^ 5 / (n : ℝ)) * ((16 / c₂ ^ 2) * (n : ℝ) ^ (-(3 : ℝ) / 4)) *
          (((1 + 2 / α) * (2 * Real.pi) ^ (-α / 2) * Real.sqrt (2 / c₂)) ^ 3 *
            (p : ℝ) ^ (-(3 : ℝ) / 2)) +
        C₆ * (sTilde ^ 6 / (n : ℝ)) * ((16 / c₂ ^ 2) * (n : ℝ) ^ (-(3 : ℝ) / 4)) *
          (((1 + 2 / α) * (2 * Real.pi) ^ (-α / 2) * Real.sqrt (2 / c₂)) ^ 4 *
            (p : ℝ) ^ (-2 : ℝ)) +
        3 * α * (2 * Real.pi) ^ (-α / 2) * ((n : ℝ) * (p : ℝ)) ^ (-(5 : ℝ) / 12) *
          Real.sqrt (2 * (n : ℝ) * (p : ℝ)) * sTilde / (n : ℝ) := rfl
    rw [hrpe]
    linarith [hlin_sum, hquad_main, hq_neg, hp3, hp4, hp5, hp6, hsum_le]
  have hr0_ge : (1 / (n : ℝ)) * ∑ i : Fin n, ∑ j : Fin p,
      ((gaussianPDFReal 0 1 (r₀ * E i j - ε i j)) ^ α - (gaussianPDFReal 0 1 (r₀ * E i j)) ^ α) ≥
      (α * c₂ / c₁) * (1 - δ / 2) - (α / 2) * (c₂ / c₁) -
        rankZeroPerturbErr α C₃ C₄ C₅ C₆ n p := by
    have hmvt_neg : -(3 * α * (2 * Real.pi) ^ (-α / 2) * ((n : ℝ) * (p : ℝ)) ^ (-(5 : ℝ) / 12) *
        Real.sqrt (2 * (n : ℝ) * (p : ℝ)) * sTilde / (n : ℝ)) ≤
        (1 / (n : ℝ)) * ∑ i : Fin n, ∑ j : Fin p,
          (((gaussianPDFReal 0 1 (r₀ * E i j - ε i j)) ^ α -
              (gaussianPDFReal 0 1 (r₀ * E i j)) ^ α) -
            ((gaussianPDFReal 0 1 (E i j - ε i j)) ^ α - (gaussianPDFReal 0 1 (E i j)) ^ α)) := by
      refine (neg_le_neg hmvt_sum).trans ?_
      rw [← mul_neg]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun j _ ↦ neg_le_of_abs_le (le_rfl)
    have hsplit : (1 / (n : ℝ)) * ∑ i : Fin n, ∑ j : Fin p,
        (((gaussianPDFReal 0 1 (r₀ * E i j - ε i j)) ^ α -
            (gaussianPDFReal 0 1 (r₀ * E i j)) ^ α) -
          ((gaussianPDFReal 0 1 (E i j - ε i j)) ^ α - (gaussianPDFReal 0 1 (E i j)) ^ α)) =
        (1 / (n : ℝ)) * ∑ i : Fin n, ∑ j : Fin p,
          ((gaussianPDFReal 0 1 (r₀ * E i j - ε i j)) ^ α -
            (gaussianPDFReal 0 1 (r₀ * E i j)) ^ α) -
        (1 / (n : ℝ)) * ∑ i : Fin n, ∑ j : Fin p,
          ((gaussianPDFReal 0 1 (E i j - ε i j)) ^ α - (gaussianPDFReal 0 1 (E i j)) ^ α) := by
      simp_rw [Finset.sum_sub_distrib]; ring
    have hlin_mon : (α * c₂ / c₁) * (1 - δ / 2) ≤
        (α * c₂ / c₁) * Real.sqrt (rowScoreEnergy α E / ((n : ℝ) * c₂)) :=
      mul_le_mul_of_nonneg_left hSy_rt (by positivity)
    linarith [hcubic_sum, hmvt_neg, hsplit, hlin_mon]
  have hpen1 : (p : ℝ) * σ₀ ^ α * (dicmrNormal α θ₁ X - dpdObjective (gaussianPDFReal 0 1) α θ₁ X) =
      ((n : ℝ) + (p : ℝ)) / (2 * (n : ℝ)) * r₁ ^ α * (c₂ / c₁) := by
    dsimp only [c₁, c₂]
    rw [dicmrNormal_def, add_sub_cancel_left]
    have hr1_pow : σ₀ ^ α * θ₁.sigma ^ (-α) = r₁ ^ α := by
      rw [Real.rpow_neg hθ₁_pos.le, ← div_eq_mul_inv, Real.div_rpow hσ₀.le hθ₁_pos.le]
    calc (p : ℝ) * σ₀ ^ α * (((1 : ℕ) : ℝ) * ((n : ℝ) + (p : ℝ)) /
          (2 * (n : ℝ) * (p : ℝ)) * (2 * Real.pi) ^ (-α / 2) * θ₁.sigma ^ (-α) *
          ((1 + α) / (1 + 2 * α)) ^ ((3 : ℝ) / 2))
        = ((n : ℝ) + (p : ℝ)) / (2 * (n : ℝ)) * (σ₀ ^ α * θ₁.sigma ^ (-α)) *
            ((2 * Real.pi) ^ (-α / 2) * ((1 + α) / (1 + 2 * α)) ^ ((3 : ℝ) / 2)) := by
          push_cast; field_simp [hn_pos.ne', hp_pos.ne']
      _ = _ := by
          rw [hr1_pow, ← gaussScoreW_const_div_gaussScoreC1 (by linarith)]
  have hdicmr0 : dicmrNormal α θ₀ X = dpdObjective (gaussianPDFReal 0 1) α θ₀ X := by
    rw [dicmrNormal_def]; simp
  have hdiff_obj : ((n : ℝ) + (p : ℝ)) / (2 * (n : ℝ)) * r₁ ^ α * (c₂ / c₁) <
      (p : ℝ) * σ₀ ^ α * (dpdObjective (gaussianPDFReal 0 1) α θ₀ X -
        dpdObjective (gaussianPDFReal 0 1) α theta1 X) := by
    rw [hX_diff]
    exact hgap_det.trans_le (mul_le_mul_of_nonneg_left hr0_ge (mul_nonneg h1a.le hr₀_a))
  have hscaled_pos : 0 < (p : ℝ) * σ₀ ^ α * (dicmrNormal α θ₀ X - dicmrNormal α θ₁ X) := by
    have hdpd_ge : (p : ℝ) * σ₀ ^ α * (dpdObjective (gaussianPDFReal 0 1) α θ₀ X -
        dpdObjective (gaussianPDFReal 0 1) α theta1 X) ≤
        (p : ℝ) * σ₀ ^ α * (dpdObjective (gaussianPDFReal 0 1) α θ₀ X -
          dpdObjective (gaussianPDFReal 0 1) α θ₁ X) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_left hopt _) (by positivity)
    have hsplit : (p : ℝ) * σ₀ ^ α * (dicmrNormal α θ₀ X - dicmrNormal α θ₁ X) =
        (p : ℝ) * σ₀ ^ α * (dpdObjective (gaussianPDFReal 0 1) α θ₀ X -
          dpdObjective (gaussianPDFReal 0 1) α θ₁ X) -
        (p : ℝ) * σ₀ ^ α * (dicmrNormal α θ₁ X - dpdObjective (gaussianPDFReal 0 1) α θ₁ X) := by
      rw [hdicmr0]; ring
    linarith [hpen1, hdiff_obj, hdpd_ge, hsplit]
  exact sub_pos.mp (pos_of_mul_pos_right hscaled_pos (by positivity))

end Papers.arxiv_2510_19583
