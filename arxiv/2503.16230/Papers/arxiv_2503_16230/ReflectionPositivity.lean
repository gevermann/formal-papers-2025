module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Braides, Fabrizio Caragiulo,
   "Modulated phases in Ising systems with long-range antiferromagnetic and short-range
   ferromagnetic interactions", arXiv:2503.16230 (v1), https://arxiv.org/abs/2503.16230. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_16230.LaplaceKernel

import Mathlib.Analysis.PSeries
import Mathlib.Data.Finset.Max
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Reflection Positivity and Exact Chessboard Lower Bound

Finite-ring Laplace kernel representation of `energyAF` on spin lists, asymmetric reflection
positivity via an explicit sum-of-squares kernel identity, and the exact chessboard lower bound.

## Main declarations

* `two_mul_energy_ge_reflection`: asymmetric reflection positivity
  `E(u ++ u.reverse) + E(v.reverse ++ v) ≤ 2 E(u ++ v)` for `Even (u ++ v).length`.
* `energy_ge_sum_blocks_periodicEnergyPerSite`: exact chessboard lower bound comparing
  `energy h.sum p J (stateOfBlocks h)` with the multiplicity-counted sum of `b * e(b)` over `h`.

## Source correspondence

* Compiled lines 227 and 259–295 of `BraCar.tex`
  (`arXiv:2503.16230v1`): Section 2.2, Theorem 2.2, reflection positivity
  and iterated-reflection chessboard lower bound.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_16230

open MeasureTheory ProbabilityTheory Set

/-! ### Step 1: Finite-ring Laplace kernel representation on spin lists -/

private theorem getElem_eq_of_eq {α : Type*} (L : List α) {i j : ℕ} (h : i = j)
    (hi : i < L.length) (hj : j < L.length) : L[i]'hi = L[j]'hj := by subst h; rfl

private def spinOfList (S : List Bool) : ZMod S.length → Bool :=
  if h0 : S.length = 0 then fun _ ↦ true
  else have : NeZero S.length := ⟨h0⟩; fun i ↦ S[i.val]'(ZMod.val_lt i)

private theorem spinOfList_apply {S : List Bool} [NeZero S.length] (i : ZMod S.length) :
    spinOfList S i = S[i.val]'(ZMod.val_lt i) := by simp [spinOfList, NeZero.ne S.length]

private def spinCorr (S : List Bool) (d : ℕ) : ℝ :=
  ∑ i : Fin S.length, isingSpin S[i.val] *
    isingSpin (S[(i.val + d + 1) % S.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero fun h0 ↦
      Fin.elim0 (h0 ▸ i))))

private theorem abs_spinCorr_le (S : List Bool) (d : ℕ) : |spinCorr S d| ≤ S.length :=
  (Finset.abs_sum_le_sum_abs _ _).trans (by simp [abs_mul, abs_isingSpin])

private theorem sum_fin_zmod_shift {L : ℕ} [NeZero L] (σ : ZMod L → Bool) (m : ZMod L) :
    (∑ i : Fin L, isingSpin (σ (i.val : ZMod L)) * isingSpin (σ ((i.val : ZMod L) + m))) =
      ∑ x : ZMod L, isingSpin (σ x) * isingSpin (σ (x + m)) :=
  Fintype.sum_equiv (ZMod.finEquiv L).toEquiv _ _ fun i ↦ by simp [zmod_finEquiv_eq_natCast]

private theorem energyAF_spinOfList_eq_tsum {S : List Bool} (hL : 0 < S.length)
    {p : ℝ} (hp : 1 < p) :
    energyAF S.length p (spinOfList S) = 2 * ∑' d : ℕ, spinCorr S d / ((d + 1 : ℝ) ^ p) := by
  have : NeZero S.length := ⟨hL.ne'⟩
  rw [energy_eq_full_int_sum hL hp]
  let g : Fin S.length → ℤ → ℝ := fun i k ↦ if k = 0 then 0
    else isingSpin (spinOfList S (i.val : ZMod S.length)) *
      isingSpin (spinOfList S (((k + i.val : ℤ) : ZMod S.length))) / |(k : ℝ)| ^ p
  have hg_eq : ∀ i : Fin S.length, (∑' j : ℤ, if j = (i : ℤ) then 0
      else isingSpin (spinOfList S (i.val : ZMod S.length)) *
        isingSpin (spinOfList S (j : ZMod S.length)) / |(i.val : ℝ) - j| ^ p) =
      ∑' k : ℤ, g i k := fun i ↦ by
    rw [← (Equiv.addRight (i.val : ℤ)).tsum_eq]; refine tsum_congr fun k ↦ ?_
    by_cases hk : k = 0 <;> [simp [hk, g]; simp only [Equiv.coe_addRight, g, hk,
      show k + (i.val : ℤ) ≠ (i.val : ℤ) by omega, ↓reduceIte,
      show (i.val : ℝ) - ((k + i.val : ℤ) : ℝ) = -(k : ℝ) by push_cast; ring, abs_neg]]
  simp_rw [hg_eq]
  have hs_dom : Summable (fun k : ℤ ↦ if k = 0 then (0 : ℝ) else 1 / |(k : ℝ)| ^ p) := by
    refine Summable.of_nonneg_of_le (fun k ↦ by split_ifs <;> positivity) (fun k ↦ ?_)
      (Real.summable_abs_int_rpow hp)
    split_ifs <;> [positivity; rw [one_div, ← Real.rpow_neg (abs_nonneg _)]]
  have hhas_i : ∀ i : Fin S.length,
      HasSum (fun d : ℕ ↦ g i (d + 1 : ℕ) + g i (-((d + 1 : ℕ) : ℤ))) (∑' k : ℤ, g i k) :=
    fun i ↦ by
      have hsg : Summable (g i) := Summable.of_norm_bounded hs_dom fun k ↦ by
        dsimp only [g]; split_ifs with hk <;> [simp; rw [Real.norm_eq_abs, abs_div, abs_mul,
          abs_isingSpin, abs_isingSpin, mul_one,
          abs_of_pos (Real.rpow_pos_of_pos (abs_pos.mpr (by exact_mod_cast hk)) p)]]
      have hnat := hsg.hasSum.nat_add_neg
      rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one] at hnat; simpa [g] using hnat
  have hterm : ∀ d : ℕ, 2 * (spinCorr S d / ((d + 1 : ℝ) ^ p)) =
      ∑ i : Fin S.length, (g i (d + 1 : ℕ) + g i (-((d + 1 : ℕ) : ℤ))) := fun d ↦ by
    rw [Finset.sum_add_distrib]
    have habs1 : |((-((d + 1 : ℕ) : ℤ) : ℤ) : ℝ)| = (d + 1 : ℝ) := by
      push_cast; rw [abs_neg, abs_of_pos (by positivity)]
    have habs2 : |(((d + 1 : ℕ) : ℤ) : ℝ)| = (d + 1 : ℝ) := by
      push_cast; exact abs_of_pos (by positivity)
    have h1 : (∑ i : Fin S.length, g i (d + 1 : ℕ)) = spinCorr S d / ((d + 1 : ℝ) ^ p) := by
      rw [spinCorr, Finset.sum_div]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hvj : (((((d + 1 : ℕ) : ℤ) + i.val : ℤ) : ZMod S.length)).val =
          (i.val + d + 1) % S.length := by
        rw [show ((((d + 1 : ℕ) : ℤ) + i.val : ℤ) : ZMod S.length) =
          ((i.val + d + 1 : ℕ) : ZMod S.length) by push_cast; ring, ZMod.val_natCast]
      simp only [g, show ((d + 1 : ℕ) : ℤ) ≠ 0 by omega, ↓reduceIte, habs2, spinOfList_apply]
      rw [getElem_eq_of_eq S (ZMod.val_natCast_of_lt i.isLt) _ _, getElem_eq_of_eq S hvj _ _]
    have h2 : (∑ i : Fin S.length, g i (-((d + 1 : ℕ) : ℤ))) =
        ∑ i : Fin S.length, g i (d + 1 : ℕ) := by
      simp only [g, show -((d + 1 : ℕ) : ℤ) ≠ 0 by omega, show ((d + 1 : ℕ) : ℤ) ≠ 0 by omega,
        ↓reduceIte, habs1, habs2, ← Finset.sum_div]; congr 1
      let m : ZMod S.length := ((d + 1 : ℕ) : ZMod S.length)
      simp_rw [show ∀ i : Fin S.length, (((-((d + 1 : ℕ) : ℤ) + i.val : ℤ) : ZMod S.length)) =
          (i.val : ZMod S.length) + (-m) from fun _ ↦ by simp only [m]; push_cast; ring,
        show ∀ i : Fin S.length, (((((d + 1 : ℕ) : ℤ) + i.val : ℤ) : ZMod S.length)) =
          (i.val : ZMod S.length) + m from fun _ ↦ by simp only [m]; push_cast; ring,
        sum_fin_zmod_shift]
      exact (Fintype.sum_equiv (Equiv.addRight m) _ _ fun x ↦ by
        simp [Equiv.coe_addRight, mul_comm]).symm
    rw [h2, h1]; ring
  rw [← ((hasSum_sum (s := Finset.univ) fun i _ ↦ hhas_i i).congr_fun hterm).tsum_eq,
    tsum_mul_left]

private theorem energyAF_spinOfList_eq_integral_tsum {S : List Bool} (hL : 0 < S.length)
    {p : ℝ} (hp : 1 < p) :
    energyAF S.length p (spinOfList S) = (2 / Real.Gamma p) * ∫ α : ℝ in Ioi 0,
      α ^ (p - 1) * ∑' d : ℕ, spinCorr S d * Real.exp (-α * (d + 1 : ℝ)) := by
  rw [energyAF_spinOfList_eq_tsum hL hp]
  let F : ℕ → ℝ → ℝ := fun d α ↦ spinCorr S d * (α ^ (p - 1) * Real.exp (-α * (d + 1 : ℝ)))
  have hp0 : 0 < p := by linarith
  have hG : Real.Gamma p ≠ 0 := (Real.Gamma_pos_of_pos hp0).ne'
  have hF_int : ∀ d : ℕ, IntegrableOn (F d) (Ioi 0) := fun d ↦
    (integrableOn_rpow_exp_neg hp0 (by positivity)).const_mul (spinCorr S d)
  have h_one_div : ∀ d : ℕ, (∫ α : ℝ in Ioi 0, α ^ (p - 1) * Real.exp (-α * (d + 1 : ℝ))) =
      Real.Gamma p * (1 / ((d + 1 : ℝ) ^ p)) := fun d ↦ by
    rw [one_div_rpow_eq_integral (by positivity : (0 : ℝ) < d + 1) hp0, ← mul_assoc,
      mul_inv_cancel₀ hG, one_mul]
  have hpseries : Summable (fun d : ℕ ↦ 1 / ((d + 1 : ℝ) ^ p)) :=
    ((Real.summable_one_div_nat_add_rpow 1 p).mpr hp).congr fun _ ↦ by
      rw [abs_of_pos (by positivity)]
  have hF_sum : Summable (fun d : ℕ ↦ ∫ α : ℝ in Ioi 0, ‖F d α‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun d ↦ ?_)
      (hpseries.mul_left ((S.length : ℝ) * Real.Gamma p))
    rw [show (∫ α : ℝ in Ioi 0, ‖F d α‖) =
        |spinCorr S d| * (Real.Gamma p * (1 / ((d + 1 : ℝ) ^ p))) by
      rw [← h_one_div d, ← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun α (hα : 0 < α) ↦ by
        rw [Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hα.le _) (Real.exp_pos _).le)], ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (abs_spinCorr_le S d) (Real.Gamma_pos_of_pos hp0).le)
      (by positivity)
  have hpull : (∫ α : ℝ in Ioi 0, ∑' d : ℕ, F d α) =
      ∫ α : ℝ in Ioi 0, α ^ (p - 1) * ∑' d : ℕ, spinCorr S d * Real.exp (-α * (d + 1 : ℝ)) :=
    setIntegral_congr_fun measurableSet_Ioi fun α _ ↦ by
      rw [← tsum_mul_left]; exact tsum_congr fun d ↦ by dsimp only [F]; ring
  have hhas2 : HasSum (fun d : ℕ ↦ Real.Gamma p * (spinCorr S d / ((d + 1 : ℝ) ^ p)))
      (∫ α : ℝ in Ioi 0, α ^ (p - 1) * ∑' d : ℕ, spinCorr S d * Real.exp (-α * (d + 1 : ℝ))) := by
    rw [← hpull]; refine (hasSum_integral_of_summable_integral_norm hF_int hF_sum).congr_fun
      fun d ↦ by dsimp only [F]; rw [integral_const_mul, h_one_div d]; ring
  have htsum := hhas2.tsum_eq
  rw [tsum_mul_left] at htsum; rw [← htsum]; field_simp

private noncomputable def spinPolyP : List Bool → ℝ → ℝ
  | [], _ => 0
  | b :: S, α => isingSpin b + Real.exp (-α) * spinPolyP S α

private noncomputable def spinPolyPt (S : List Bool) (α : ℝ) : ℝ := spinPolyP S.reverse α

private noncomputable def spinQuadQ : List Bool → ℝ → ℝ
  | [], _ => 0
  | b :: S, α => isingSpin b * Real.exp (-α) * spinPolyP S α + spinQuadQ S α

private noncomputable def spinKernel (S : List Bool) (α : ℝ) : ℝ :=
  spinQuadQ S α +
    (Real.exp (-α) / (1 - Real.exp (-α * S.length))) * spinPolyPt S α * spinPolyP S α

private theorem spinPolyP_append (A B : List Bool) (α : ℝ) :
    spinPolyP (A ++ B) α = spinPolyP A α + Real.exp (-α * A.length) * spinPolyP B α := by
  induction A with
  | nil => simp [spinPolyP]
  | cons b A ih =>
    simp only [List.cons_append, spinPolyP, ih, List.length_cons, Nat.cast_add, Nat.cast_one]
    rw [show Real.exp (-α * ((A.length : ℝ) + 1)) = Real.exp (-α) * Real.exp (-α * A.length) by
      rw [← Real.exp_add]; congr 1; ring]; ring

private theorem spinPolyPt_append (A B : List Bool) (α : ℝ) :
    spinPolyPt (A ++ B) α = Real.exp (-α * B.length) * spinPolyPt A α + spinPolyPt B α := by
  simp only [spinPolyPt, List.reverse_append, spinPolyP_append, List.length_reverse]; ring

private theorem spinQuadQ_append (A B : List Bool) (α : ℝ) :
    spinQuadQ (A ++ B) α =
      spinQuadQ A α + spinQuadQ B α + Real.exp (-α) * spinPolyPt A α * spinPolyP B α := by
  induction A with
  | nil => simp [spinQuadQ, spinPolyPt, spinPolyP]
  | cons b A ih =>
    simp only [List.cons_append, spinQuadQ, spinPolyP_append, ih, spinPolyPt, List.reverse_cons,
      List.length_reverse, spinPolyP]; ring

private theorem sum_fin_cons {b : Bool} {S : List Bool} (f : ℕ → Bool → ℝ) :
    (∑ i : Fin (b :: S).length, f i.val (b :: S)[i.val]) =
      f 0 b + ∑ i : Fin S.length, f (i.val + 1) S[i.val] :=
  (Fintype.sum_equiv (Fin.castOrderIso (List.length_cons (a := b) (as := S))).toEquiv
    (fun i : Fin (b :: S).length ↦ f i.val (b :: S)[i.val])
    (fun i : Fin (S.length + 1) ↦ f i.val ((b :: S)[i.val]'(by simp [i.isLt])))
    fun _ ↦ rfl).trans (by rw [Fin.sum_univ_succ]; simp)

private theorem spinPolyP_eq_fin_sum (S : List Bool) (α : ℝ) :
    spinPolyP S α = ∑ i : Fin S.length, isingSpin S[i.val] * Real.exp (-α * i.val) := by
  induction S with
  | nil => simp [spinPolyP]
  | cons b S ih =>
    rw [spinPolyP, ih, sum_fin_cons fun n x ↦ isingSpin x * Real.exp (-α * n)]
    simp only [Nat.cast_zero, mul_zero, Real.exp_zero, mul_one, Nat.cast_add, Nat.cast_one,
      Finset.mul_sum]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show Real.exp (-α * ((i.val : ℝ) + 1)) = Real.exp (-α) * Real.exp (-α * i.val) by
      rw [← Real.exp_add]; congr 1; ring]; ring

private theorem spinPolyPt_eq_fin_sum (S : List Bool) (α : ℝ) :
    spinPolyPt S α =
      ∑ i : Fin S.length, isingSpin S[i.val] * Real.exp (-α * ((S.length : ℝ) - 1 - i.val)) := by
  induction S with
  | nil => simp [spinPolyPt, spinPolyP]
  | cons b S ih =>
    rw [spinPolyPt, List.reverse_cons, spinPolyP_append, List.length_reverse]
    simp only [spinPolyP, mul_zero, add_zero]; rw [← spinPolyPt, ih,
      sum_fin_cons fun n x ↦ isingSpin x * Real.exp (-α * (((b :: S).length : ℝ) - 1 - n))]
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_sub_cancel_right,
      sub_zero, show ∀ i : Fin S.length, (S.length : ℝ) - ((i.val : ℝ) + 1) =
        (S.length : ℝ) - 1 - i.val from fun _ ↦ by ring]; ring

private theorem spinQuadQ_eq_fin_sum (S : List Bool) (α : ℝ) :
    spinQuadQ S α = ∑ i : Fin S.length, ∑ j : Fin S.length,
      if i.val < j.val then
        isingSpin S[i.val] * isingSpin S[j.val] * Real.exp (-α * ((j.val : ℝ) - i.val))
      else 0 := by
  induction S with
  | nil => simp [spinQuadQ]
  | cons b S ih =>
    have h2 (m : ℕ) (x : Bool) := sum_fin_cons (b := b) (S := S) fun n y ↦
      if m < n then isingSpin x * isingSpin y * Real.exp (-α * ((n : ℝ) - m)) else 0
    rw [spinQuadQ, spinPolyP_eq_fin_sum, ih, sum_fin_cons fun m x ↦ ∑ j : Fin (b :: S).length,
      if m < j.val then isingSpin x * isingSpin (b :: S)[j.val] * Real.exp (-α * ((j.val : ℝ) - m))
      else 0]
    simp_rw [h2]
    simp only [lt_self_iff_false, Nat.not_lt_zero, ↓reduceIte, zero_add, Nat.zero_lt_succ,
      Nat.succ_lt_succ_iff, Nat.cast_zero, sub_zero, Nat.cast_add, Nat.cast_one, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show Real.exp (-α * ((j.val : ℝ) + 1)) = Real.exp (-α) * Real.exp (-α * j.val) by
        rw [← Real.exp_add]; congr 1; ring]; ring
    · exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring_nf

private def finProdNatEquiv {L : ℕ} (hL : 0 < L) : Fin L × ℕ ≃ ℕ where
  toFun q := q.2 * L + q.1.val
  invFun k := (⟨k % L, Nat.mod_lt k hL⟩, k / L)
  left_inv := fun ⟨j, m⟩ ↦ Prod.ext
    (Fin.ext (by dsimp only; rw [Nat.mul_comm m L, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]))
    (by dsimp only; rw [Nat.mul_comm m L, Nat.mul_add_div hL, Nat.div_eq_of_lt j.isLt, add_zero])
  right_inv k := by dsimp only; rw [Nat.mul_comm (k / L) L, Nat.div_add_mod]

private theorem tsum_spinCorr_exp_eq_spinKernel {S : List Bool} (hL : 0 < S.length)
    {α : ℝ} (hα : 0 < α) :
    (∑' d : ℕ, spinCorr S d * Real.exp (-α * (d + 1 : ℝ))) = spinKernel S α := by
  let L := S.length
  let term : Fin L → ℕ → ℝ := fun i d ↦
    isingSpin S[i.val] * isingSpin (S[(i.val + d + 1) % L]'(Nat.mod_lt _ hL)) *
      Real.exp (-α * (d + 1 : ℝ))
  have hterm_sum : ∀ i : Fin L, Summable (term i) := fun _ ↦ by
    have hr : Real.exp (-α) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hα)
    refine Summable.of_norm_bounded
      ((summable_geometric_of_lt_one (Real.exp_pos _).le hr).mul_left (Real.exp (-α))) fun d ↦ ?_
    dsimp only [term]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_isingSpin, abs_isingSpin, mul_one, one_mul,
      abs_of_pos (Real.exp_pos _), ← Real.exp_nat_mul, ← Real.exp_add]
    exact le_of_eq (by congr 1; ring)
  rw [show (fun d : ℕ ↦ spinCorr S d * Real.exp (-α * (d + 1 : ℝ))) =
      fun d : ℕ ↦ ∑ i : Fin L, term i d from funext fun _ ↦ by
        simp [spinCorr, Finset.sum_mul, term, L],
    (hasSum_sum fun i _ ↦ (hterm_sum i).hasSum).tsum_eq]
  have heach : ∀ i : Fin L, (∑' d : ℕ, term i d) =
      (∑ j : Fin L, if i.val < j.val then
          isingSpin S[i.val] * isingSpin S[j.val] * Real.exp (-α * ((j.val : ℝ) - i.val)) else 0) +
      (Real.exp (-α) / (1 - Real.exp (-α * L))) *
        (isingSpin S[i.val] * Real.exp (-α * ((L : ℝ) - 1 - i.val))) * spinPolyP S α := by
    intro i; let r : ℕ := L - 1 - i.val
    have hsh := ((hasSum_nat_add_iff' r).mpr (hterm_sum i).hasSum).tsum_eq
    rw [show (∑' d : ℕ, term i d) = (∑ d ∈ Finset.range r, term i d) + ∑' k : ℕ, term i (k + r)
      by linarith]; congr 1
    · rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun d hd ↦ (⟨i.val + 1 + d, by simp [r] at hd; omega⟩ : Fin L))
        (fun d _ ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega)
        (fun _ _ _ _ h ↦ by simpa [Fin.ext_iff] using h)
        (fun j hj ↦ ⟨j.val - i.val - 1, ?_, Fin.ext (by dsimp only; simp at hj; omega)⟩)
        fun d hd ↦ ?_
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        simp only [Finset.mem_range, r]; have := j.isLt; omega
      · simp only [Finset.mem_range, r] at hd
        have hlt : i.val + 1 + d < L := by omega
        have hmod : (i.val + d + 1) % L = i.val + 1 + d := by
          rw [show i.val + d + 1 = i.val + 1 + d by omega, Nat.mod_eq_of_lt hlt]
        simp only [term]; rw [getElem_eq_of_eq S hmod _ hlt]; congr 2; push_cast; ring
    · rw [← (finProdNatEquiv hL).tsum_eq]
      have hs_prod : Summable (fun q : Fin L × ℕ ↦ term i (finProdNatEquiv hL q + r)) :=
        (finProdNatEquiv hL).summable_iff.mpr ((summable_nat_add_iff r).mpr (hterm_sum i))
      rw [hs_prod.tsum_prod, tsum_fintype]
      have hr_exp : Real.exp (-α * L) < 1 := by
        rw [neg_mul]
        exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hα (Nat.cast_pos.mpr hL)))
      have hgeom := (hasSum_geometric_of_lt_one (Real.exp_pos _).le hr_exp).tsum_eq
      have hinner : ∀ j : Fin L, (∑' m : ℕ, term i (finProdNatEquiv hL (j, m) + r)) =
          ((Real.exp (-α) / (1 - Real.exp (-α * L))) *
            (isingSpin S[i.val] * Real.exp (-α * ((L : ℝ) - 1 - i.val)))) *
            (isingSpin S[j.val] * Real.exp (-α * j.val)) := fun j ↦ by
        have hir : i.val + r + 1 = L := by have := i.isLt; omega
        have hrcast : (r : ℝ) = (L : ℝ) - 1 - i.val := by
          rw [show r = L - (i.val + 1) by omega, Nat.cast_sub i.isLt]; push_cast; ring
        have hfun : (fun m : ℕ ↦ term i (finProdNatEquiv hL (j, m) + r)) =
            fun m : ℕ ↦ (Real.exp (-α) *
              (isingSpin S[i.val] * Real.exp (-α * ((L : ℝ) - 1 - i.val))) *
              (isingSpin S[j.val] * Real.exp (-α * j.val))) * (Real.exp (-α * L)) ^ m := by
          ext m; simp only [term, finProdNatEquiv, Equiv.coe_fn_mk]
          have hmod : (i.val + (m * L + j.val + r) + 1) % L = j.val := by
            rw [show i.val + (m * L + j.val + r) + 1 = j.val + (m + 1) * L by
              calc i.val + (m * L + j.val + r) + 1 = j.val + (m * L + (i.val + r + 1)) := by ring
                _ = j.val + (m + 1) * L := by rw [hir]; ring,
              Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]
          rw [getElem_eq_of_eq S hmod _ j.isLt, ← Real.exp_nat_mul,
            show Real.exp (-α * (((m * L + j.val + r : ℕ) : ℝ) + 1)) =
              Real.exp (-α) * Real.exp (-α * ((L : ℝ) - 1 - i.val)) *
                Real.exp (-α * j.val) * Real.exp ((m : ℝ) * (-α * L)) by
              rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1
              push_cast [hrcast]; ring]; ring
        rw [hfun, tsum_mul_left, hgeom, div_eq_mul_inv]; ring
      simp_rw [hinner, ← Finset.mul_sum, spinPolyP_eq_fin_sum]; ring
  simp_rw [heach, Finset.sum_add_distrib]
  unfold spinKernel; rw [spinQuadQ_eq_fin_sum, spinPolyPt_eq_fin_sum]; congr 1
  simp only [L, Finset.sum_mul, Finset.mul_sum]

private theorem integrableOn_mul_spinPolyP {f : ℝ → ℝ → ℝ}
    (hf : ∀ d > 0, IntegrableOn (f d) (Ioi 0))
    (hstep : ∀ d α, f d α * Real.exp (-α) = f (d + 1) α) {d : ℝ} (hd : 0 < d) (A : List Bool) :
    IntegrableOn (fun α ↦ f d α * spinPolyP A α) (Ioi 0) := by
  induction A generalizing d with
  | nil => simp [spinPolyP]
  | cons b A ih =>
    refine IntegrableOn.congr_fun (((hf d hd).const_mul (isingSpin b)).add
      (ih (d := d + 1) (by linarith))) (fun α _ ↦ ?_) measurableSet_Ioi
    simp only [Pi.add_apply, spinPolyP]; rw [← hstep d α]; ring

private theorem integrableOn_rpow_mul_spinQuadQ {p : ℝ} (hp : 0 < p) (S : List Bool) :
    IntegrableOn (fun α : ℝ ↦ α ^ (p - 1) * spinQuadQ S α) (Ioi 0) := by
  induction S with
  | nil => simp [spinQuadQ]
  | cons b S ih =>
    have h1 := integrableOn_mul_spinPolyP (f := fun d α ↦ α ^ (p - 1) * Real.exp (-α * d))
      (fun _ hd ↦ integrableOn_rpow_exp_neg hp hd)
      (fun d α ↦ by rw [mul_assoc, ← Real.exp_add]; congr 2; ring) zero_lt_one S
    refine IntegrableOn.congr_fun ((h1.const_mul (isingSpin b)).add ih)
      (fun α _ ↦ ?_) measurableSet_Ioi
    simp only [Pi.add_apply, spinQuadQ, mul_one]; ring

private theorem integrableOn_rpow_mul_spinKernel {S : List Bool} (hL : 0 < S.length)
    {p : ℝ} (hp : 1 < p) :
    IntegrableOn (fun α : ℝ ↦ α ^ (p - 1) * spinKernel S α) (Ioi 0) := by
  have hN : (0 : ℝ) < S.length := Nat.cast_pos.mpr hL
  let g0 : ℝ → ℝ → ℝ :=
    fun d α ↦ α ^ (p - 1) * Real.exp (-α * d) / (1 - Real.exp (-α * S.length))
  have hg0 : ∀ d α, g0 d α * Real.exp (-α) = g0 (d + 1) α := fun d α ↦ by
    dsimp only [g0]; rw [div_mul_eq_mul_div, mul_assoc, ← Real.exp_add]; congr 3; ring
  have hP1 : ∀ d > 0, IntegrableOn (fun α ↦ g0 d α * spinPolyP S α) (Ioi 0) := fun d hd ↦
    integrableOn_mul_spinPolyP (fun _ hd' ↦ integrableOn_rpow_exp_div_one_sub hp hd' hN) hg0 hd S
  have hP := integrableOn_mul_spinPolyP (f := fun d α ↦ g0 d α * spinPolyP S α) hP1
    (fun d α ↦ by rw [mul_right_comm, hg0]) zero_lt_one S.reverse
  refine IntegrableOn.congr_fun ((integrableOn_rpow_mul_spinQuadQ (by linarith) S).add hP)
    (fun α _ ↦ ?_) measurableSet_Ioi
  simp only [Pi.add_apply, spinKernel, spinPolyPt, g0, mul_one]; ring

private theorem energyAF_spinOfList_eq_integral_spinKernel {S : List Bool} (hL : 0 < S.length)
    {p : ℝ} (hp : 1 < p) :
    energyAF S.length p (spinOfList S) =
      (2 / Real.Gamma p) * ∫ α : ℝ in Ioi 0, α ^ (p - 1) * spinKernel S α := by
  rw [energyAF_spinOfList_eq_integral_tsum hL hp]; congr 1
  exact setIntegral_congr_fun measurableSet_Ioi fun α (hα : 0 < α) ↦ by
    rw [tsum_spinCorr_exp_eq_spinKernel hL hα]

/-! ### Step 2: Sum-of-squares identity and asymmetric spin reflection positivity -/

private def negRev (X : List Bool) : List Bool := (X.map (! ·)).reverse

@[simp] private theorem negRev_length (X : List Bool) : (negRev X).length = X.length := by
  simp [negRev]

private theorem spinPolyP_map_not (X : List Bool) (α : ℝ) :
    spinPolyP (X.map (! ·)) α = -spinPolyP X α := by
  induction X with
  | nil => simp [spinPolyP]
  | cons b X ih => simp only [List.map_cons, spinPolyP, isingSpin_not, ih]; ring

private theorem spinQuadQ_map_not (X : List Bool) (α : ℝ) :
    spinQuadQ (X.map (! ·)) α = spinQuadQ X α := by
  induction X with
  | nil => simp [spinQuadQ]
  | cons b X ih => simp only [List.map_cons, spinQuadQ, isingSpin_not, spinPolyP_map_not, ih]; ring

private theorem spinQuadQ_reverse (X : List Bool) (α : ℝ) :
    spinQuadQ X.reverse α = spinQuadQ X α := by
  induction X with
  | nil => rfl
  | cons _ _ ih => simp only [List.reverse_cons, spinQuadQ_append, ih, spinQuadQ, spinPolyPt,
      List.reverse_reverse, spinPolyP]; ring

private theorem spinKernel_append_negRev {U W : List Bool} (hU : 0 < U.length)
    (hW : 0 < W.length) {α : ℝ} (hα : 0 < α) :
    spinKernel (U ++ negRev W) α = spinQuadQ U α + spinQuadQ W α + Real.exp (-α) *
      (Real.exp (-α * W.length) * spinPolyP U α * spinPolyPt U α +
        Real.exp (-α * U.length) * spinPolyP W α * spinPolyPt W α -
        spinPolyP U α * spinPolyP W α - spinPolyPt U α * spinPolyPt W α) /
      (1 - Real.exp (-α * U.length) * Real.exp (-α * W.length)) := by
  have hP_nr : spinPolyP (negRev W) α = -spinPolyPt W α := by
    rw [negRev, ← List.map_reverse, spinPolyP_map_not, spinPolyPt]
  have hPt_nr : spinPolyPt (negRev W) α = -spinPolyP W α := by
    rw [spinPolyPt, negRev, List.reverse_reverse, spinPolyP_map_not]
  have hQ_nr : spinQuadQ (negRev W) α = spinQuadQ W α := by
    rw [negRev, spinQuadQ_reverse, spinQuadQ_map_not]
  unfold spinKernel; rw [spinQuadQ_append, hQ_nr, spinPolyPt_append, spinPolyP_append, hP_nr,
    hPt_nr, List.length_append, negRev_length, Nat.cast_add]
  have hexp_add : Real.exp (-α * ((U.length : ℝ) + W.length)) =
      Real.exp (-α * U.length) * Real.exp (-α * W.length) := by rw [← Real.exp_add]; congr 1; ring
  have hxy_lt : Real.exp (-α * U.length) * Real.exp (-α * W.length) < 1 := by
    rw [← hexp_add, neg_mul]
    exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hα (by positivity)))
  rw [hexp_add, add_assoc (spinQuadQ U α + spinQuadQ W α)]; congr 1
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, add_div' _ _ _ (sub_pos.mpr hxy_lt).ne']
  congr 1; ring

private theorem reflection_sos_identity {x y : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hy0 : 0 < y) (hy1 : y < 1) (p₁ q₁ p₂ q₂ : ℝ) :
    2 * (y * p₁ * q₁ + x * p₂ * q₂ - p₁ * p₂ - q₁ * q₂) / (1 - x * y) -
        (2 * x * p₁ * q₁ - p₁ ^ 2 - q₁ ^ 2) / (1 - x ^ 2) -
        (2 * y * p₂ * q₂ - p₂ ^ 2 - q₂ ^ 2) / (1 - y ^ 2) =
      ((1 + y) * (p₁ + q₁) - (1 + x) * (p₂ + q₂)) ^ 2 / (2 * (1 + x) * (1 + y) * (1 - x * y)) +
        ((1 - y) * (p₁ - q₁) - (1 - x) * (p₂ - q₂)) ^ 2 /
          (2 * (1 - x) * (1 - y) * (1 - x * y)) := by
  have hxy : 1 - x * y ≠ 0 := by nlinarith
  have hx2 : 1 - x ^ 2 ≠ 0 := by nlinarith
  have hy2 : 1 - y ^ 2 ≠ 0 := by nlinarith
  have hd1 : 2 * (1 + x) * (1 + y) * (1 - x * y) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by linarith) (by linarith)) hxy
  have hd2 : 2 * (1 - x) * (1 - y) * (1 - x * y) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by linarith) (by linarith)) hxy
  rw [div_sub_div _ _ hxy hx2, div_sub_div _ _ (mul_ne_zero hxy hx2) hy2, div_add_div _ _ hd1 hd2,
    div_eq_div_iff (mul_ne_zero (mul_ne_zero hxy hx2) hy2) (mul_ne_zero hd1 hd2)]; ring

private theorem spinKernel_reflection_nonneg {U W : List Bool} (hU : 0 < U.length)
    (hW : 0 < W.length) {α : ℝ} (hα : 0 < α) :
    0 ≤ 2 * spinKernel (U ++ negRev W) α -
      spinKernel (U ++ negRev U) α - spinKernel (W ++ negRev W) α := by
  rw [spinKernel_append_negRev hU hW hα, spinKernel_append_negRev hU hU hα,
    spinKernel_append_negRev hW hW hα]
  have hcancel : ∀ (Q₁ Q₂ e x y p₁ q₁ p₂ q₂ : ℝ),
      2 * (Q₁ + Q₂ + e * (y * p₁ * q₁ + x * p₂ * q₂ - p₁ * p₂ - q₁ * q₂) / (1 - x * y)) -
        (Q₁ + Q₁ + e * (x * p₁ * q₁ + x * p₁ * q₁ - p₁ * p₁ - q₁ * q₁) / (1 - x * x)) -
        (Q₂ + Q₂ + e * (y * p₂ * q₂ + y * p₂ * q₂ - p₂ * p₂ - q₂ * q₂) / (1 - y * y)) =
      e * (2 * (y * p₁ * q₁ + x * p₂ * q₂ - p₁ * p₂ - q₁ * q₂) / (1 - x * y) -
        (2 * x * p₁ * q₁ - p₁ ^ 2 - q₁ ^ 2) / (1 - x ^ 2) -
        (2 * y * p₂ * q₂ - p₂ ^ 2 - q₂ ^ 2) / (1 - y ^ 2)) := fun _ _ _ _ _ _ _ _ _ ↦ by ring
  have hx1 : Real.exp (-α * U.length) < 1 := by
    rw [neg_mul]; exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hα (Nat.cast_pos.mpr hU)))
  have hy1 : Real.exp (-α * W.length) < 1 := by
    rw [neg_mul]; exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hα (Nat.cast_pos.mpr hW)))
  rw [hcancel, reflection_sos_identity (Real.exp_pos _) hx1 (Real.exp_pos _) hy1]
  have : 0 < 1 - Real.exp (-α * U.length) := by linarith
  have : 0 < 1 - Real.exp (-α * W.length) := by linarith
  have : 0 < 1 - Real.exp (-α * U.length) * Real.exp (-α * W.length) := by
    have := Real.exp_pos (-α * U.length); have := Real.exp_pos (-α * W.length); nlinarith
  positivity

private theorem two_mul_energyAF_spinOfList_ge_reflection {U W : List Bool}
    (hU : 0 < U.length) (hW : 0 < W.length) {p : ℝ} (hp : 1 < p) :
    energyAF (U ++ negRev U).length p (spinOfList (U ++ negRev U)) +
      energyAF (W ++ negRev W).length p (spinOfList (W ++ negRev W)) ≤
      2 * energyAF (U ++ negRev W).length p (spinOfList (U ++ negRev W)) := by
  have hUW : 0 < (U ++ negRev W).length := by simp; omega
  have hUU : 0 < (U ++ negRev U).length := by simp; omega
  have hWW : 0 < (W ++ negRev W).length := by simp; omega
  rw [energyAF_spinOfList_eq_integral_spinKernel hUW hp,
    energyAF_spinOfList_eq_integral_spinKernel hUU hp,
    energyAF_spinOfList_eq_integral_spinKernel hWW hp, ← mul_add, mul_left_comm (2 : ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (div_pos zero_lt_two (Real.Gamma_pos_of_pos (by linarith))).le
  have hiUU := integrableOn_rpow_mul_spinKernel hUU hp
  have hiWW := integrableOn_rpow_mul_spinKernel hWW hp
  rw [← integral_add hiUU hiWW, ← integral_const_mul]
  exact setIntegral_mono_on (IntegrableOn.congr_fun (hiUU.add hiWW) (fun _ _ ↦ rfl)
    measurableSet_Ioi) ((integrableOn_rpow_mul_spinKernel hUW hp).const_mul 2) measurableSet_Ioi
    fun α (hα : 0 < α) ↦ by
      have := mul_nonneg (Real.rpow_nonneg hα.le (p - 1)) (spinKernel_reflection_nonneg hU hW hα)
      linarith

/-! ### Step 3: Asymmetric block reflection positivity -/

private theorem energyAF_stateOfBlocks_eq_spinOfList {h : List ℕ} (hsum : 0 < h.sum)
    {S : List Bool} (hS : blocksBools true h = S) (p : ℝ) :
    energyAF h.sum p (stateOfBlocks h) = energyAF S.length p (spinOfList S) := by
  have hcast : ∀ {m n : ℕ} (heq : m = n) (σ : ZMod n → Bool),
      energyAF m p (fun i ↦ σ (ZMod.cast i)) = energyAF n p σ ∧
        ∀ i : ZMod m, ((ZMod.cast i : ZMod n)).val = i.val := by intro m n heq σ; subst heq; simp
  have hlen : h.sum = S.length := by rw [← hS, blocksBools_length]
  have : NeZero h.sum := ⟨hsum.ne'⟩; have : NeZero S.length := ⟨(hlen ▸ hsum).ne'⟩
  rw [← (hcast hlen (spinOfList S)).1]; congr 1; ext i
  rw [stateOfBlocks_apply, spinOfList_apply]
  have hi_b : i.val < (blocksBools true h).length := by rw [blocksBools_length]; exact ZMod.val_lt i
  have hopt : (blocksBools true h)[i.val]? = S[(ZMod.cast i : ZMod S.length).val]? := by
    rw [hS, (hcast hlen (spinOfList S)).2 i]
  rw [List.getElem?_eq_getElem hi_b, List.getElem?_eq_getElem (ZMod.val_lt _)] at hopt
  exact Option.some.inj hopt

private theorem sum_pos_of_ne_nil {u : List ℕ} (hu : u ≠ []) (hpos : ∀ b ∈ u, 0 < b) :
    0 < u.sum := by
  cases u with | nil => exact (hu rfl).elim | cons a _ =>
    rw [List.sum_cons]; have := hpos a (by simp); omega

/-- Asymmetric reflection positivity for periodic block-array spin states. -/
theorem two_mul_energy_ge_reflection {u v : List ℕ} (hu_ne : u ≠ []) (hv_ne : v ≠ [])
    (hu_pos : ∀ b ∈ u, 0 < b) (hv_pos : ∀ b ∈ v, 0 < b) (heven : Even (u ++ v).length)
    {p : ℝ} (hp : 1 < p) (J : ℝ) :
    energy (u ++ u.reverse).sum p J (stateOfBlocks (u ++ u.reverse)) +
      energy (v.reverse ++ v).sum p J (stateOfBlocks (v.reverse ++ v)) ≤
      2 * energy (u ++ v).sum p J (stateOfBlocks (u ++ v)) := by
  have hu_len_pos := List.length_pos_of_ne_nil hu_ne
  have hv_len_pos := List.length_pos_of_ne_nil hv_ne
  have hu_sum_pos := sum_pos_of_ne_nil hu_ne hu_pos
  have hv_sum_pos := sum_pos_of_ne_nil hv_ne hv_pos
  have hfer_uu := energyFer_stateOfBlocks (h := u ++ u.reverse)
    (fun b hb ↦ (List.mem_append.mp hb).elim (hu_pos b) fun h ↦ hu_pos b (List.mem_reverse.mp h))
    ⟨u.length, by simp⟩ (by simp; omega) J
  have hfer_vv := energyFer_stateOfBlocks (h := v.reverse ++ v)
    (fun b hb ↦ (List.mem_append.mp hb).elim (fun h ↦ hv_pos b (List.mem_reverse.mp h)) (hv_pos b))
    ⟨v.length, by simp⟩ (by simp; omega) J
  have hfer_uv := energyFer_stateOfBlocks (h := u ++ v)
    (fun b hb ↦ (List.mem_append.mp hb).elim (hu_pos b) (hv_pos b)) heven (by simp; omega) J
  have hfer_eq : energyFer (u ++ u.reverse).sum J (stateOfBlocks (u ++ u.reverse)) +
      energyFer (v.reverse ++ v).sum J (stateOfBlocks (v.reverse ++ v)) =
      2 * energyFer (u ++ v).sum J (stateOfBlocks (u ++ v)) := by
    rw [hfer_uu, hfer_vv, hfer_uv]
    simp only [List.sum_append, List.sum_reverse, List.length_append, List.length_reverse,
      Nat.cast_add]; ring
  let U := blocksBools true u; let W := blocksBools true v.reverse
  have hS_vv : blocksBools true (v.reverse ++ v) = W ++ negRev W := by
    simpa [W, negRev, List.reverse_reverse] using blocksBools_append_reverse true v.reverse
  have hS_uv : blocksBools true (u ++ v) = U ++ negRev W := by
    rw [blocksBools_append]
    have hev_iff : Even u.length ↔ Even v.length := by
      rwa [List.length_append, Nat.even_add] at heven
    have hW_negRev : negRev W = blocksBools (if Even v.length then true else false) v := by
      simp only [W, negRev, blocksBools_reverse, List.map_reverse, List.reverse_reverse,
        ← blocksBools_not]; split_ifs <;> rfl
    rw [hW_negRev]; congr 1
    by_cases hu : Even u.length <;> [simp [hu, hev_iff.mp hu]; simp [hu, mt hev_iff.mpr hu]]
  have haf_uu := energyAF_stateOfBlocks_eq_spinOfList (S := U ++ negRev U)
    (by simp [List.sum_append, hu_sum_pos]) (blocksBools_append_reverse true u) p
  have haf_vv := energyAF_stateOfBlocks_eq_spinOfList (by simp [List.sum_append, hv_sum_pos])
    hS_vv p
  have haf_uv := energyAF_stateOfBlocks_eq_spinOfList (by simp [List.sum_append, hu_sum_pos])
    hS_uv p
  have haf_ineq := two_mul_energyAF_spinOfList_ge_reflection
    (U := U) (W := W) (by simp [U, blocksBools_length, hu_sum_pos])
    (by simp [W, blocksBools_length, hv_sum_pos]) hp
  simp only [energy_def]; linarith

/-! ### Step 4: Max-run finite optimization and exact chessboard lower bound -/

private noncomputable def blockBaseline (p J : ℝ) (w : List ℕ) : ℝ :=
  (w.map fun b : ℕ ↦ (b : ℝ) * periodicEnergyPerSite p J b).sum

private noncomputable def blockExcess (p J : ℝ) (w : List ℕ) : ℝ :=
  energy w.sum p J (stateOfBlocks w) - blockBaseline p J w

private def rotList (k : ℕ) (w : List ℕ) : List ℕ := w.drop k ++ w.take k

private theorem blockExcess_rotList {w : List ℕ} (hev : Even w.length) (k : ℕ) (p J : ℝ) :
    blockExcess p J (rotList k w) = blockExcess p J w := by
  unfold blockExcess rotList; rw [energy_stateOfBlocks_rotate w hev k p J]; congr 1
  simp only [blockBaseline, List.map_append, List.sum_append]
  rw [add_comm, ← List.sum_append, ← List.map_append, List.take_append_drop]

private theorem blockExcess_reflection {u v : List ℕ} (hu_ne : u ≠ []) (hv_ne : v ≠ [])
    (hu_pos : ∀ b ∈ u, 0 < b) (hv_pos : ∀ b ∈ v, 0 < b) (heven : Even (u ++ v).length)
    {p : ℝ} (hp : 1 < p) (J : ℝ) :
    blockExcess p J (u ++ u.reverse) + blockExcess p J (v.reverse ++ v) ≤
      2 * blockExcess p J (u ++ v) := by
  unfold blockExcess
  have hE := two_mul_energy_ge_reflection hu_ne hv_ne hu_pos hv_pos heven hp J
  simp only [blockBaseline, List.map_append, List.sum_append, List.map_reverse, List.sum_reverse]
  linarith

private theorem blockExcess_replicate_even {m b : ℕ} (hm : 1 ≤ m) (hb : 0 < b)
    {p : ℝ} (hp : 1 < p) (J : ℝ) :
    blockExcess p J (List.replicate (2 * m) b) = 0 := by
  unfold blockExcess blockBaseline
  have hper := energy_periodic_blocks hb ⟨m, by ring⟩ (by omega : 2 ≤ 2 * m) hp J
  rw [div_eq_iff (by positivity : ((2 * m : ℕ) : ℝ) * (b : ℝ) ≠ 0)] at hper
  rw [hper, List.map_replicate, List.sum_replicate, nsmul_eq_mul]; ring

private def listsOfLen (S : Finset ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | n + 1 => (S ×ˢ listsOfLen S n).map
      ⟨fun q ↦ q.1 :: q.2, fun _ _ h ↦ Prod.ext (List.cons.inj h).1 (List.cons.inj h).2⟩

private theorem mem_listsOfLen {S : Finset ℕ} {n : ℕ} {w : List ℕ} :
    w ∈ listsOfLen S n ↔ w.length = n ∧ ∀ b ∈ w, b ∈ S := by
  induction n generalizing w with
  | zero => cases w <;> simp [listsOfLen]
  | succ n ih =>
    cases w with
    | nil => simp [listsOfLen]
    | cons a ws =>
      simp only [listsOfLen, Finset.mem_map, Finset.mem_product, Prod.exists,
        List.length_cons, Nat.add_right_cancel_iff, List.mem_cons, forall_eq_or_imp]
      refine ⟨fun ⟨x, xs, ⟨hx, hxs⟩, hc⟩ ↦ ?_, fun ⟨hlen, ha, hws⟩ ↦
        ⟨a, ws, ⟨ha, ih.mpr ⟨hlen, hws⟩⟩, rfl⟩⟩
      obtain ⟨rfl, rfl⟩ := List.cons.inj hc; exact ⟨(ih.mp hxs).1, hx, (ih.mp hxs).2⟩

private def runLen (a : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: xs => if x = a then runLen a xs + 1 else 0

private def headRun (w : List ℕ) : ℕ := runLen (w.headD 0) w

private theorem take_runLen (a : ℕ) (L : List ℕ) :
    L.take (runLen a L) = List.replicate (runLen a L) a ∧ runLen a L ≤ L.length := by
  induction L with
  | nil => simp [runLen]
  | cons x xs ih =>
    simp only [runLen, List.length_cons]; split_ifs with h
    · subst h; exact ⟨by simp [List.take_succ_cons, List.replicate_succ, ih.1], by omega⟩
    · simp

private theorem le_runLen_replicate_append (a n : ℕ) (ys : List ℕ) :
    n ≤ runLen a (List.replicate n a ++ ys) := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ _ _ => simp only [List.replicate_succ, List.cons_append, runLen, ↓reduceIte]; omega

/-- Exact chessboard lower bound: for any nonempty even-length array `h` of positive block sizes,
the periodic energy is at least the sum of `b * e(b)` over all blocks `b` of `h`. -/
theorem energy_ge_sum_blocks_periodicEnergyPerSite {h : List ℕ} (hne : h ≠ [])
    (heven : Even h.length) (hpos : ∀ b ∈ h, 0 < b) {p : ℝ} (hp : 1 < p) (J : ℝ) :
    (h.map fun b : ℕ ↦ (b : ℝ) * periodicEnergyPerSite p J b).sum ≤
      energy h.sum p J (stateOfBlocks h) := by
  suffices h0 : 0 ≤ blockExcess p J h by unfold blockExcess blockBaseline at h0; linarith
  obtain ⟨m, hm_eq⟩ := heven
  have hm : 1 ≤ m := by have := List.length_pos_of_ne_nil hne; omega
  let S : Finset ℕ := h.toFinset; let Ω : Finset (List ℕ) := listsOfLen S (2 * m)
  have hS_pos : ∀ b ∈ S, 0 < b := fun b hb ↦ hpos b (List.mem_toFinset.mp hb)
  have hh_mem : h ∈ Ω := mem_listsOfLen.mpr ⟨by omega, fun _ hb ↦ List.mem_toFinset.mpr hb⟩
  obtain ⟨w₀, hw₀_mem, hw₀_min⟩ := Ω.exists_min_image (blockExcess p J) ⟨h, hh_mem⟩
  let M : Finset (List ℕ) := Ω.filter fun w ↦ blockExcess p J w ≤ blockExcess p J w₀
  have hrot_M : ∀ {w : List ℕ}, w ∈ M → ∀ k : ℕ, rotList k w ∈ M := fun {w} hw k ↦ by
    obtain ⟨hw_Ω, hw_le⟩ := Finset.mem_filter.mp hw
    obtain ⟨hw_len, hw_S⟩ := mem_listsOfLen.mp hw_Ω
    refine Finset.mem_filter.mpr ⟨mem_listsOfLen.mpr ⟨by
      simp only [rotList, List.length_append]
      rw [Nat.add_comm, ← List.length_append, List.take_append_drop, hw_len], fun b hb ↦
      hw_S b ((List.mem_append.mp hb).elim List.mem_of_mem_drop List.mem_of_mem_take)⟩,
      (blockExcess_rotList ⟨m, by omega⟩ k p J).le.trans hw_le⟩
  have hrefl_M : ∀ {u v : List ℕ}, u ++ v ∈ M → u.length = m → v.length = m →
      u ++ u.reverse ∈ M := fun {u v} huv_M hu_len hv_len ↦ by
    obtain ⟨huv_Ω, huv_le⟩ := Finset.mem_filter.mp huv_M
    obtain ⟨_, huv_S⟩ := mem_listsOfLen.mp huv_Ω
    have hu_S : ∀ b ∈ u, b ∈ S := fun b hb ↦ huv_S b (List.mem_append_left v hb)
    have hv_S : ∀ b ∈ v, b ∈ S := fun b hb ↦ huv_S b (List.mem_append_right u hb)
    have huur_Ω : u ++ u.reverse ∈ Ω := mem_listsOfLen.mpr ⟨by simp [hu_len]; ring, fun b hb ↦ by
      simp only [List.mem_append, List.mem_reverse] at hb; exact hb.elim (hu_S b) (hu_S b)⟩
    have hvrv_Ω : v.reverse ++ v ∈ Ω := mem_listsOfLen.mpr ⟨by simp [hv_len]; ring, fun b hb ↦ by
      simp only [List.mem_append, List.mem_reverse] at hb; exact hb.elim (hv_S b) (hv_S b)⟩
    have hrefl := blockExcess_reflection (by rintro rfl; simp at hu_len; omega)
      (by rintro rfl; simp at hv_len; omega) (fun b hb ↦ hS_pos b (hu_S b hb))
      (fun b hb ↦ hS_pos b (hv_S b hb)) ⟨m, by simp [hu_len, hv_len]⟩ hp J
    have := hw₀_min (v.reverse ++ v) hvrv_Ω
    exact Finset.mem_filter.mpr ⟨huur_Ω, by linarith⟩
  obtain ⟨w, hw_M, hw_max⟩ :=
    M.exists_max_image headRun ⟨w₀, Finset.mem_filter.mpr ⟨hw₀_mem, le_rfl⟩⟩
  obtain ⟨hw_Ω, hw_le_w₀⟩ := Finset.mem_filter.mp hw_M
  obtain ⟨hw_len, hw_S⟩ := mem_listsOfLen.mp hw_Ω
  obtain ⟨a, xs, hw_cons⟩ : ∃ a xs, w = a :: xs :=
    List.exists_cons_of_ne_nil fun h0 ↦ by subst h0; simp at hw_len; omega
  have ha_w : a ∈ w := hw_cons ▸ List.mem_cons_self
  let r := headRun w
  have hr_def : r = runLen a w := by simp [r, headRun, hw_cons]
  have hr1 : 1 ≤ r := by simp [hr_def, hw_cons, runLen]
  have hw_take : w.take r = List.replicate r a := by rw [hr_def]; exact (take_runLen a w).1
  have hr_le : r ≤ w.length := by rw [hr_def]; exact (take_runLen a w).2
  have hr_eq : r = 2 * m := by
    by_contra hr_ne
    let k := min r m; let A := w.take k; let B := (w.drop k).take m; let C := (w.drop k).drop m
    have hk_le_r : k ≤ r := Nat.min_le_left r m
    have hr_lt_2k : r < 2 * k := by dsimp only [r, k] at *; have := Nat.min_le_right r m; omega
    have hA_rep : A = List.replicate k a := by
      dsimp only [A]
      rw [show w.take k = (w.take r).take k by rw [List.take_take, Nat.min_eq_left hk_le_r],
        hw_take, List.take_replicate, Nat.min_eq_left hk_le_r]
    have hw_decomp : (A ++ B) ++ C = w := by
      simp only [A, B, C, List.append_assoc, List.take_append_drop]
    have hAB_len : (A ++ B).length = k + m := by
      simp [hA_rep, B, hw_len]; have := Nat.min_le_right r m; omega
    have hrot1 : rotList (k + m) w = (C ++ A) ++ B := by
      unfold rotList; rw [← hw_decomp, ← hAB_len, List.drop_left, List.take_left, List.append_assoc]
    have hrefl_CA_M : (C ++ A) ++ (C ++ A).reverse ∈ M :=
      hrefl_M (hrot1 ▸ hrot_M hw_M (k + m))
        (by simp [C, hA_rep, hw_len]; have := Nat.min_le_right r m; omega)
        (by simp [B, hw_len]; have := Nat.min_le_right r m; omega)
    have hCA_eq : (C ++ A) ++ (C ++ A).reverse = C ++ (List.replicate (2 * k) a ++ C.reverse) := by
      rw [List.reverse_append, hA_rep, List.reverse_replicate, List.append_assoc,
        ← List.append_assoc (List.replicate k a), ← List.replicate_add, show k + k = 2 * k by ring]
    let w'' := rotList C.length ((C ++ A) ++ (C ++ A).reverse)
    have hw''_eq : w'' = List.replicate (2 * k) a ++ (C.reverse ++ C) := by
      dsimp only [w'', rotList]; rw [hCA_eq, List.drop_left, List.take_left, List.append_assoc]
    obtain ⟨n', hn'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : 2 * k ≠ 0)
    have hge : 2 * k ≤ headRun w'' := by
      rw [headRun, show w''.headD 0 = a by rw [hw''_eq, hn']; simp [List.replicate_succ], hw''_eq]
      exact le_runLen_replicate_append a (2 * k) _
    have hle := hw_max w'' (hrot_M hrefl_CA_M C.length)
    change headRun w'' ≤ r at hle; omega
  have hw_rep : w = List.replicate (2 * m) a := by
    rw [← List.take_of_length_le (by omega : w.length ≤ 2 * m), ← hr_eq]; exact hw_take
  have hw_zero : blockExcess p J w = 0 := by
    rw [hw_rep]; exact blockExcess_replicate_even hm (hS_pos a (hw_S a ha_w)) hp J
  have := hw₀_min h hh_mem; linarith

end Papers.arxiv_2503_16230

end
