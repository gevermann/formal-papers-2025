module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhibin Yan, "When Tangent Plane = Limit of
   Secant Plane", arXiv:2502.10484 (v1), https://arxiv.org/abs/2502.10484v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_10484.Defs
public import Papers.arxiv_2502_10484.SecantPlane

import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# Main Theorem: Total Differentiability as Uniform Limit of Secant Planes

Complete formalization of the main theorem of Zhibin Yan, *"When Tangent Plane = Limit of
Secant Plane"* (`arXiv:2502.10484v1`), characterizing total differentiability of a function
$f : \mathbb{R}^2 \to \mathbb{R}$ at $P$ via convergence of secant plane slope matrices along
all sequences $\{A_k\}, \{B_k\} \to P$ satisfying $\sin \angle(A_k - P, B_k - P) \ge p > 0$,
and identifying the limit with the total derivative (Jacobian matrix) $J$.

## Main declarations

- `Papers.arxiv_2502_10484.SecantLimitCondition`: Statement 2 of the main theorem (existence of
  the limit of secant slope matrices for all $0 < p < 1$ and sequences $A_k, B_k \to P$ with
  $\sin \theta_k \ge p$).
- `Papers.arxiv_2502_10484.tendsto_secantSlopeMatrix_of_hasFDerivAt`: Statement 1 $\Rightarrow$
  Statement 2 and identification of the limit matrix as the Jacobian $J$.
- `Papers.arxiv_2502_10484.secantLimitCondition_limit_unique`: uniqueness of the limiting
  $1 \times 2$ matrix across all uniformly non-degenerate sequences.
- `Papers.arxiv_2502_10484.hasFDerivAt_of_secantLimitCondition`: Statement 2 $\Rightarrow$
  Statement 1 via the orthogonal companion sequence $B_k$.
- `Papers.arxiv_2502_10484.differentiableAt_iff_secantLimitCondition`: equivalence between total
  differentiability of $f$ at $P$ and `SecantLimitCondition f P`.
- `Papers.arxiv_2502_10484.hasFDerivAt_iff_forall_tendsto_secantSlopeMatrix`: equivalence
  identifying the total derivative $J$ explicitly as the uniform secant slope limit.

## Source correspondence

- `TangentPlane.tex`, lines 158–180 (`\label{Theorem}`, Eqs. `\ref{EqTheta}` and `\ref{EqKey}`):
  main equivalence theorem and identification of the limit with $J$.
- `TangentPlane.tex`, lines 182–262: proof of Statement 1 $\Rightarrow$ Statement 2.
- `TangentPlane.tex`, lines 264–325: proof of Statement 2 $\Rightarrow$ Statement 1.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2502_10484

open Filter Topology InnerProductGeometry

public section

/-- Statement 2 of the main theorem (`TangentPlane.tex`, lines 162–177): for every $0 < p < 1$
and every pair of sequences $\{A_k\}, \{B_k\}$ in $\mathbb{R}^2 \setminus \{P\}$ converging to
$P$ with $\sin \angle(A_k - P, B_k - P) \ge p$ for all $k$, the $1 \times 2$ secant slope
matrix sequence converges. -/
def SecantLimitCondition (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (P : EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∀ p : ℝ, 0 < p → p < 1 →
    ∀ A B : ℕ → EuclideanSpace ℝ (Fin 2),
      (∀ k, A k ≠ P) → (∀ k, B k ≠ P) →
      Tendsto A atTop (𝓝 P) → Tendsto B atTop (𝓝 P) →
      (∀ k, p ≤ Real.sin (angle (A k - P) (B k - P))) →
      ∃ J : Matrix (Fin 1) (Fin 2) ℝ,
        Tendsto (fun k ↦ secantSlopeMatrix f P (A k) (B k)) atTop (𝓝 J)

theorem secantLimitCondition_def (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (P : EuclideanSpace ℝ (Fin 2)) :
    SecantLimitCondition f P =
      (∀ p : ℝ, 0 < p → p < 1 →
        ∀ A B : ℕ → EuclideanSpace ℝ (Fin 2),
          (∀ k, A k ≠ P) → (∀ k, B k ≠ P) →
          Tendsto A atTop (𝓝 P) → Tendsto B atTop (𝓝 P) →
          (∀ k, p ≤ Real.sin (angle (A k - P) (B k - P))) →
          ∃ J : Matrix (Fin 1) (Fin 2) ℝ,
            Tendsto (fun k ↦ secantSlopeMatrix f P (A k) (B k)) atTop (𝓝 J)) := by
  unfold SecantLimitCondition
  rfl

@[simp]
theorem secantLimitCondition_iff (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (P : EuclideanSpace ℝ (Fin 2)) :
    SecantLimitCondition f P ↔
      ∀ p : ℝ, 0 < p → p < 1 →
        ∀ A B : ℕ → EuclideanSpace ℝ (Fin 2),
          (∀ k, A k ≠ P) → (∀ k, B k ≠ P) →
          Tendsto A atTop (𝓝 P) → Tendsto B atTop (𝓝 P) →
          (∀ k, p ≤ Real.sin (angle (A k - P) (B k - P))) →
          ∃ J : Matrix (Fin 1) (Fin 2) ℝ,
            Tendsto (fun k ↦ secantSlopeMatrix f P (A k) (B k)) atTop (𝓝 J) :=
  Iff.rfl

/-- **Statement 1 $\Rightarrow$ Statement 2** (with explicit limit $J$): if $f$ has total
derivative represented by $J$ at $P$, then for any sequences $A_k, B_k \to P$ with $A_k \ne P$,
$B_k \ne P$, and $\sin \angle(A_k - P, B_k - P) \ge p > 0$, the secant slope matrix
$\mathrm{secantSlopeMatrix}\ f\ P\ A_k\ B_k$ converges to $J$. -/
theorem tendsto_secantSlopeMatrix_of_hasFDerivAt {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {J : Matrix (Fin 1) (Fin 2) ℝ} {P : EuclideanSpace ℝ (Fin 2)}
    (hf : HasFDerivAt f (jacobianCLM J) P) {p : ℝ} (hp : 0 < p)
    {A B : ℕ → EuclideanSpace ℝ (Fin 2)} (hA : ∀ k, A k ≠ P) (hB : ∀ k, B k ≠ P)
    (hAlim : Tendsto A atTop (𝓝 P)) (hBlim : Tendsto B atTop (𝓝 P))
    (hsin : ∀ k, p ≤ Real.sin (angle (A k - P) (B k - P))) :
    Tendsto (fun k ↦ secantSlopeMatrix f P (A k) (B k)) atTop (𝓝 J) := by
  have hrem := (hasFDerivAt_jacobianCLM_iff f J P).mp hf
  have hA0 : Tendsto (fun k ↦ A k - P) atTop (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨by simpa using hAlim.sub (tendsto_const_nhds (x := P)),
      Eventually.of_forall fun k ↦ sub_ne_zero.mpr (hA k)⟩
  have hB0 : Tendsto (fun k ↦ B k - P) atTop (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨by simpa using hBlim.sub (tendsto_const_nhds (x := P)),
      Eventually.of_forall fun k ↦ sub_ne_zero.mpr (hB k)⟩
  have hremA :
      Tendsto (fun k ↦ |f (A k) - f P - jacobianCLM J (A k - P)| / ‖A k - P‖) atTop (𝓝 0) := by
    simpa [Function.comp_def, add_sub_cancel, jacobianCLM_apply] using hrem.comp hA0
  have hremB :
      Tendsto (fun k ↦ |f (B k) - f P - jacobianCLM J (B k - P)| / ‖B k - P‖) atTop (𝓝 0) := by
    simpa [Function.comp_def, add_sub_cancel, jacobianCLM_apply] using hrem.comp hB0
  have hbound :
      Tendsto (fun k ↦ p⁻¹ * (|f (A k) - f P - jacobianCLM J (A k - P)| / ‖A k - P‖ +
        |f (B k) - f P - jacobianCLM J (B k - P)| / ‖B k - P‖)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (hremA.add hremB)
  refine tendsto_pi_nhds.2 fun i ↦ tendsto_pi_nhds.2 fun j ↦ ?_
  fin_cases i
  have hdiff0 :
      Tendsto (fun k ↦ (secantSlopeMatrix f P (A k) (B k) - J) 0 j) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound
      (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    rw [Real.norm_eq_abs]
    exact abs_secantSlopeMatrix_sub_entry_le f hp (hA k) (hB k) (hsin k) J j
  have hsum := hdiff0.add (tendsto_const_nhds (x := J 0 j))
  simpa using hsum

private noncomputable def orthRefSeqA (P : EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    EuclideanSpace ℝ (Fin 2) :=
  P + (((k : ℝ) + 1)⁻¹) • EuclideanSpace.single (0 : Fin 2) 1

private noncomputable def orthRefSeqB (P : EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    EuclideanSpace ℝ (Fin 2) :=
  P + (((k : ℝ) + 1)⁻¹) • EuclideanSpace.single (1 : Fin 2) 1

private theorem orthRefSeqA_ne (P : EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    orthRefSeqA P k ≠ P := by
  intro h
  have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
  have hk : (k : ℝ) + 1 ≠ 0 := by positivity
  simp [orthRefSeqA, hk] at h0

private theorem orthRefSeqB_ne (P : EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    orthRefSeqB P k ≠ P := by
  intro h
  have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
  have hk : (k : ℝ) + 1 ≠ 0 := by positivity
  simp [orthRefSeqB, hk] at h1

private theorem tendsto_inv_nat_add_one :
    Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
  have h : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  simpa only [one_div] using h

private theorem tendsto_orthRefSeqA (P : EuclideanSpace ℝ (Fin 2)) :
    Tendsto (orthRefSeqA P) atTop (𝓝 P) := by
  unfold orthRefSeqA
  have h := (tendsto_const_nhds (x := P)).add
    (tendsto_inv_nat_add_one.smul (tendsto_const_nhds (x := EuclideanSpace.single (0 : Fin 2) 1)))
  simpa using h

private theorem tendsto_orthRefSeqB (P : EuclideanSpace ℝ (Fin 2)) :
    Tendsto (orthRefSeqB P) atTop (𝓝 P) := by
  unfold orthRefSeqB
  have h := (tendsto_const_nhds (x := P)).add
    (tendsto_inv_nat_add_one.smul (tendsto_const_nhds (x := EuclideanSpace.single (1 : Fin 2) 1)))
  simpa using h

private theorem sin_angle_orthRefSeq (P : EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    Real.sin (angle (orthRefSeqA P k - P) (orthRefSeqB P k - P)) = 1 := by
  have hinner : inner ℝ (orthRefSeqA P k - P) (orthRefSeqB P k - P) = 0 := by
    simp [orthRefSeqA, orthRefSeqB, PiLp.inner_apply]
  rw [sin_eq_one_iff_angle_eq_pi_div_two]
  exact (inner_eq_zero_iff_angle_eq_pi_div_two _ _).mp hinner

/-- Uniqueness of the limiting secant slope matrix: under `SecantLimitCondition f P`, there
exists a single $1 \times 2$ matrix $J$ to which $\mathrm{secantSlopeMatrix}\ f\ P\ A_k\ B_k$
converges for *every* admissible pair of sequences $\{A_k\}, \{B_k\}$. -/
theorem secantLimitCondition_limit_unique {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {P : EuclideanSpace ℝ (Fin 2)} (hcond : SecantLimitCondition f P) :
    ∃ J : Matrix (Fin 1) (Fin 2) ℝ,
      ∀ p : ℝ, 0 < p → p < 1 →
        ∀ A B : ℕ → EuclideanSpace ℝ (Fin 2),
          (∀ k, A k ≠ P) → (∀ k, B k ≠ P) →
          Tendsto A atTop (𝓝 P) → Tendsto B atTop (𝓝 P) →
          (∀ k, p ≤ Real.sin (angle (A k - P) (B k - P))) →
          Tendsto (fun k ↦ secantSlopeMatrix f P (A k) (B k)) atTop (𝓝 J) := by
  obtain ⟨J₀, hJ₀⟩ := hcond (1 / 2) (by norm_num) (by norm_num) (orthRefSeqA P) (orthRefSeqB P)
    (orthRefSeqA_ne P) (orthRefSeqB_ne P) (tendsto_orthRefSeqA P) (tendsto_orthRefSeqB P)
    (fun k ↦ by rw [sin_angle_orthRefSeq]; norm_num)
  refine ⟨J₀, fun p hp0 hp1 A B hA hB hAlim hBlim hsin ↦ ?_⟩
  obtain ⟨J₁, hJ₁⟩ := hcond p hp0 hp1 A B hA hB hAlim hBlim hsin
  let A' : ℕ → EuclideanSpace ℝ (Fin 2) :=
    fun n ↦ if Even n then orthRefSeqA P (n / 2) else A (n / 2)
  let B' : ℕ → EuclideanSpace ℝ (Fin 2) :=
    fun n ↦ if Even n then orthRefSeqB P (n / 2) else B (n / 2)
  have hA'lim : Tendsto A' atTop (𝓝 P) := by
    rw [Metric.tendsto_nhds] at hAlim ⊢
    have hA0 := Metric.tendsto_nhds.mp (tendsto_orthRefSeqA P)
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hA0 ε hε)
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hAlim ε hε)
    refine eventually_atTop.mpr ⟨2 * max N₀ N₁, fun n hn ↦ ?_⟩
    have hn2 : max N₀ N₁ ≤ n / 2 := (Nat.le_div_iff_mul_le (by norm_num)).mpr (by linarith)
    by_cases hev : Even n
    · simpa [A', hev] using hN₀ (n / 2) (le_trans (le_max_left _ _) hn2)
    · simpa [A', hev] using hN₁ (n / 2) (le_trans (le_max_right _ _) hn2)
  have hB'lim : Tendsto B' atTop (𝓝 P) := by
    rw [Metric.tendsto_nhds] at hBlim ⊢
    have hB0 := Metric.tendsto_nhds.mp (tendsto_orthRefSeqB P)
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hB0 ε hε)
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hBlim ε hε)
    refine eventually_atTop.mpr ⟨2 * max N₀ N₁, fun n hn ↦ ?_⟩
    have hn2 : max N₀ N₁ ≤ n / 2 := (Nat.le_div_iff_mul_le (by norm_num)).mpr (by linarith)
    by_cases hev : Even n
    · simpa [B', hev] using hN₀ (n / 2) (le_trans (le_max_left _ _) hn2)
    · simpa [B', hev] using hN₁ (n / 2) (le_trans (le_max_right _ _) hn2)
  have hp'0 : 0 < min p (1 / 2) := lt_min hp0 (by norm_num)
  have hp'1 : min p (1 / 2) < 1 := lt_of_le_of_lt (min_le_left _ _) hp1
  obtain ⟨J', hJ'⟩ := hcond (min p (1 / 2)) hp'0 hp'1 A' B'
    (fun n ↦ by by_cases hev : Even n <;> simp [A', hev, orthRefSeqA_ne, hA])
    (fun n ↦ by by_cases hev : Even n <;> simp [B', hev, orthRefSeqB_ne, hB])
    hA'lim hB'lim
    (fun n ↦ by
      by_cases hev : Even n
      · simp only [A', B', hev, ↓reduceIte, sin_angle_orthRefSeq]
        exact le_trans (min_le_right _ _) (by norm_num)
      · simp only [A', B', hev, ↓reduceIte]
        exact le_trans (min_le_left _ _) (hsin (n / 2)))
  have heven : Tendsto (fun k ↦ secantSlopeMatrix f P (A' (2 * k)) (B' (2 * k))) atTop (𝓝 J') :=
    hJ'.comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by omega⟩)
  have hodd :
      Tendsto (fun k ↦ secantSlopeMatrix f P (A' (2 * k + 1)) (B' (2 * k + 1))) atTop (𝓝 J') :=
    hJ'.comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by omega⟩)
  have hevenEq : (fun k ↦ secantSlopeMatrix f P (A' (2 * k)) (B' (2 * k))) =
      fun k ↦ secantSlopeMatrix f P (orthRefSeqA P k) (orthRefSeqB P k) := by
    ext k
    have hev : Even (2 * k) := even_two_mul k
    simp [A', B', hev]
  have hoddEq : (fun k ↦ secantSlopeMatrix f P (A' (2 * k + 1)) (B' (2 * k + 1))) =
      fun k ↦ secantSlopeMatrix f P (A k) (B k) := by
    ext k
    have hodd' : ¬ Even (2 * k + 1) := by simp
    simp [A', B', hodd', Nat.mul_add_div (by norm_num : 0 < 2)]
  rw [hevenEq] at heven
  rw [hoddEq] at hodd
  have h0eq : J₀ = J' := tendsto_nhds_unique hJ₀ heven
  have h1eq : J₁ = J' := tendsto_nhds_unique hJ₁ hodd
  exact h0eq.symm ▸ h1eq ▸ hJ₁

private noncomputable def orthCompanion (P : EuclideanSpace ℝ (Fin 2))
    (A : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  P + !₂[-(A 1 - P 1), A 0 - P 0]

private theorem orthCompanion_sub_zero (P A : EuclideanSpace ℝ (Fin 2)) :
    orthCompanion P A 0 - P 0 = -(A 1 - P 1) := by
  simp [orthCompanion]

private theorem orthCompanion_sub_one (P A : EuclideanSpace ℝ (Fin 2)) :
    orthCompanion P A 1 - P 1 = A 0 - P 0 := by
  simp [orthCompanion]

private theorem norm_orthCompanion_sub (P A : EuclideanSpace ℝ (Fin 2)) :
    ‖orthCompanion P A - P‖ = ‖A - P‖ := by
  simp only [EuclideanSpace.norm_eq, Fin.sum_univ_two, PiLp.sub_apply, orthCompanion_sub_zero,
    orthCompanion_sub_one, Real.norm_eq_abs, sq_abs]
  ring_nf

private theorem orthCompanion_ne {P A : EuclideanSpace ℝ (Fin 2)} (hA : A ≠ P) :
    orthCompanion P A ≠ P := by
  intro h
  apply hA
  rw [← sub_eq_zero, ← norm_eq_zero, ← norm_orthCompanion_sub, h, sub_self, norm_zero]

private theorem sin_angle_orthCompanion {P A : EuclideanSpace ℝ (Fin 2)} :
    Real.sin (angle (A - P) (orthCompanion P A - P)) = 1 := by
  have hinner : inner ℝ (A - P) (orthCompanion P A - P) = 0 := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two,
      PiLp.sub_apply, orthCompanion_sub_zero, orthCompanion_sub_one]
    ring
  rw [sin_eq_one_iff_angle_eq_pi_div_two]
  exact (inner_eq_zero_iff_angle_eq_pi_div_two _ _).mp hinner

private theorem abs_rem_div_norm_le_orthCompanion (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    {P A : EuclideanSpace ℝ (Fin 2)} (hA : A ≠ P) (J : Matrix (Fin 1) (Fin 2) ℝ) :
    |f A - f P - jacobianCLM J (A - P)| / ‖A - P‖ ≤
      |(secantSlopeMatrix f P A (orthCompanion P A) - J) 0 0| +
        |(secantSlopeMatrix f P A (orthCompanion P A) - J) 0 1| := by
  have hAnorm : 0 < ‖A - P‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hA)
  have hdet : (secantIncrementMatrix P A (orthCompanion P A)).det ≠ 0 :=
    det_secantIncrementMatrix_ne_zero (p := 1 / 2) (by norm_num) hA (orthCompanion_ne hA)
      (by rw [sin_angle_orthCompanion]; norm_num)
  have hmul := secantSlopeMatrix_mul_secantIncrementMatrix f hdet
  have hsub :
      (secantSlopeMatrix f P A (orthCompanion P A) - J) *
        secantIncrementMatrix P A (orthCompanion P A) =
      secantValueRow f P A (orthCompanion P A) -
        J * secantIncrementMatrix P A (orthCompanion P A) := by
    rw [Matrix.sub_mul, hmul]
  have h00 := congr_fun (congr_fun hsub 0) 0
  simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two,
    secantIncrementMatrix_apply_zero, secantValueRow_apply_zero, jacobianCLM_apply,
    PiLp.sub_apply] at h00 ⊢
  have hcoord0 : |A 0 - P 0| / ‖A - P‖ ≤ 1 := by
    rw [div_le_one hAnorm]
    simpa [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (A - P) 0
  have hcoord1 : |A 1 - P 1| / ‖A - P‖ ≤ 1 := by
    rw [div_le_one hAnorm]
    simpa [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (A - P) 1
  have heq :
      (f A - f P - (J 0 0 * (A 0 - P 0) + J 0 1 * (A 1 - P 1))) / ‖A - P‖ =
        (secantSlopeMatrix f P A (orthCompanion P A) - J) 0 0 * ((A 0 - P 0) / ‖A - P‖) +
          (secantSlopeMatrix f P A (orthCompanion P A) - J) 0 1 * ((A 1 - P 1) / ‖A - P‖) := by
    rw [← h00]
    simp only [Matrix.sub_apply]
    ring
  rw [← abs_of_pos hAnorm, ← abs_div, heq]
  calc
    |(secantSlopeMatrix f P A (orthCompanion P A) - J) 0 0 * ((A 0 - P 0) / ‖A - P‖) +
        (secantSlopeMatrix f P A (orthCompanion P A) - J) 0 1 * ((A 1 - P 1) / ‖A - P‖)|
      ≤ |(secantSlopeMatrix f P A (orthCompanion P A) - J) 0 0 * ((A 0 - P 0) / ‖A - P‖)| +
          |(secantSlopeMatrix f P A (orthCompanion P A) - J) 0 1 * ((A 1 - P 1) / ‖A - P‖)| :=
        abs_add_le _ _
    _ = |(secantSlopeMatrix f P A (orthCompanion P A) - J) 0 0| * (|A 0 - P 0| / ‖A - P‖) +
          |(secantSlopeMatrix f P A (orthCompanion P A) - J) 0 1| * (|A 1 - P 1| / ‖A - P‖) := by
        simp [abs_mul, abs_div, abs_of_pos hAnorm]
    _ ≤ |(secantSlopeMatrix f P A (orthCompanion P A) - J) 0 0| * 1 +
          |(secantSlopeMatrix f P A (orthCompanion P A) - J) 0 1| * 1 := by
        gcongr
    _ = |(secantSlopeMatrix f P A (orthCompanion P A) - J) 0 0| +
          |(secantSlopeMatrix f P A (orthCompanion P A) - J) 0 1| := by
        ring

/-- **Statement 2 $\Rightarrow$ Statement 1**: if `SecantLimitCondition f P` holds, then $f$ is
totally differentiable at $P$ with total derivative represented by the unique limiting $1 \times 2$
matrix $J$. -/
theorem hasFDerivAt_of_secantLimitCondition {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {P : EuclideanSpace ℝ (Fin 2)} (hcond : SecantLimitCondition f P) :
    ∃ J : Matrix (Fin 1) (Fin 2) ℝ, HasFDerivAt f (jacobianCLM J) P := by
  obtain ⟨J₀, hJ₀⟩ := secantLimitCondition_limit_unique hcond
  refine ⟨J₀, ?_⟩
  rw [hasFDerivAt_jacobianCLM_iff, tendsto_iff_seq_tendsto]
  intro u hu
  obtain ⟨hu0, hune⟩ := tendsto_nhdsWithin_iff.mp hu
  obtain ⟨N, hN⟩ := eventually_atTop.mp hune
  let u' : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ u (k + N)
  have hu'ne : ∀ k, u' k ≠ 0 := fun k ↦ hN (k + N) (Nat.le_add_left N k)
  have hu'0 : Tendsto u' atTop (𝓝 0) := hu0.comp (tendsto_add_atTop_nat N)
  let A : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ P + u' k
  let B : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ orthCompanion P (A k)
  have hAne : ∀ k, A k ≠ P := fun k ↦ by
    simpa [A] using hu'ne k
  have hBne : ∀ k, B k ≠ P := fun k ↦ orthCompanion_ne (hAne k)
  have hAlim : Tendsto A atTop (𝓝 P) := by
    simpa [A] using tendsto_const_nhds.add hu'0
  have hBlim : Tendsto B atTop (𝓝 P) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hnorm : (fun k ↦ ‖B k - P‖) = fun k ↦ ‖A k - P‖ :=
      funext fun k ↦ norm_orthCompanion_sub P (A k)
    rw [hnorm]
    exact tendsto_iff_norm_sub_tendsto_zero.mp hAlim
  have hsin : ∀ k, (1 / 2 : ℝ) ≤ Real.sin (angle (A k - P) (B k - P)) := fun k ↦ by
    simp only [B, sin_angle_orthCompanion]
    norm_num
  have hslope := hJ₀ (1 / 2) (by norm_num) (by norm_num) A B hAne hBne hAlim hBlim hsin
  have hslope0 : Tendsto (fun k ↦ (secantSlopeMatrix f P (A k) (B k) - J₀) 0 0) atTop (𝓝 0) := by
    have h := ((tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hslope) 0)) 0).sub
      (tendsto_const_nhds (x := J₀ 0 0))
    simpa using h
  have hslope1 : Tendsto (fun k ↦ (secantSlopeMatrix f P (A k) (B k) - J₀) 0 1) atTop (𝓝 0) := by
    have h := ((tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hslope) 0)) 1).sub
      (tendsto_const_nhds (x := J₀ 0 1))
    simpa using h
  have hshift :
      Tendsto (fun k ↦ |f (P + u' k) - f P - (J₀ 0 0 * u' k 0 + J₀ 0 1 * u' k 1)| / ‖u' k‖)
        atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hslope0.abs.add hslope1.abs) (fun _ ↦ by positivity) (fun k ↦ ?_)
    have hle := abs_rem_div_norm_le_orthCompanion f (hAne k) J₀
    simpa [A, B, jacobianCLM_apply] using hle
  exact (tendsto_add_atTop_iff_nat N).mp hshift

/-- **Main Theorem (`TangentPlane.tex`, Theorem)**: a function $f : \mathbb{R}^2 \to \mathbb{R}$
is totally differentiable at $P$ if and only if for every $0 < p < 1$ and every pair of
sequences $\{A_k\}, \{B_k\} \to P$ in $\mathbb{R}^2 \setminus \{P\}$ with
$\sin \angle(A_k - P, B_k - P) \ge p$, the $1 \times 2$ secant slope matrix sequence converges. -/
theorem differentiableAt_iff_secantLimitCondition (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (P : EuclideanSpace ℝ (Fin 2)) :
    DifferentiableAt ℝ f P ↔ SecantLimitCondition f P := by
  constructor
  · intro hf
    obtain ⟨J, hJ⟩ := (differentiableAt_iff_exists_jacobian f P).mp hf
    intro p hp0 _ A B hA hB hAlim hBlim hsin
    exact ⟨J, tendsto_secantSlopeMatrix_of_hasFDerivAt hJ hp0 hA hB hAlim hBlim hsin⟩
  · intro hcond
    obtain ⟨J, hJ⟩ := hasFDerivAt_of_secantLimitCondition hcond
    exact hJ.differentiableAt

/-- **Explicit Identification of the Total Derivative (`TangentPlane.tex`, Theorem)**:
a $1 \times 2$ matrix $J$ is the total derivative (Jacobian matrix) of $f$ at $P$ if and only if
the secant slope matrices converge to $J$ along all sequences $\{A_k\}, \{B_k\} \to P$ in
$\mathbb{R}^2 \setminus \{P\}$ satisfying $\sin \angle(A_k - P, B_k - P) \ge p > 0$. -/
theorem hasFDerivAt_iff_forall_tendsto_secantSlopeMatrix (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (J : Matrix (Fin 1) (Fin 2) ℝ) (P : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt f (jacobianCLM J) P ↔
      ∀ p : ℝ, 0 < p → p < 1 →
        ∀ A B : ℕ → EuclideanSpace ℝ (Fin 2),
          (∀ k, A k ≠ P) → (∀ k, B k ≠ P) →
          Tendsto A atTop (𝓝 P) → Tendsto B atTop (𝓝 P) →
          (∀ k, p ≤ Real.sin (angle (A k - P) (B k - P))) →
          Tendsto (fun k ↦ secantSlopeMatrix f P (A k) (B k)) atTop (𝓝 J) := by
  constructor
  · intro hJ p hp0 _ A B hA hB hAlim hBlim hsin
    exact tendsto_secantSlopeMatrix_of_hasFDerivAt hJ hp0 hA hB hAlim hBlim hsin
  · intro hforall
    have hcond : SecantLimitCondition f P := fun p hp0 hp1 A B hA hB hAlim hBlim hsin ↦
      ⟨J, hforall p hp0 hp1 A B hA hB hAlim hBlim hsin⟩
    obtain ⟨J₀, hJ₀⟩ := hasFDerivAt_of_secantLimitCondition hcond
    have hlim0 := hforall (1 / 2) (by norm_num) (by norm_num) (orthRefSeqA P) (orthRefSeqB P)
      (orthRefSeqA_ne P) (orthRefSeqB_ne P) (tendsto_orthRefSeqA P) (tendsto_orthRefSeqB P)
      (fun k ↦ by rw [sin_angle_orthRefSeq]; norm_num)
    have hlimJ₀ := tendsto_secantSlopeMatrix_of_hasFDerivAt hJ₀ (p := 1 / 2) (by norm_num)
      (orthRefSeqA_ne P) (orthRefSeqB_ne P) (tendsto_orthRefSeqA P) (tendsto_orthRefSeqB P)
      (fun k ↦ by rw [sin_angle_orthRefSeq]; norm_num)
    have hJeq : J = J₀ := tendsto_nhds_unique hlim0 hlimJ₀
    rwa [hJeq]

end

end Papers.arxiv_2502_10484
