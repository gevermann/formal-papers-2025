module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anthony W. Lin, Pablo Barcelo, "The Role of
   Logic and Automata in Understanding Transformers", arXiv:2509.24024,
   https://arxiv.org/abs/2509.24024. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Nat.Factorial.Basic

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.StdBasis

/-!
# Muroga's Integer-Weight Theorem for Linear Threshold Functions

This module proves **Muroga's theorem** (`exists_int_weights_of_real_ltf`), showing that every real
linear threshold function `θ < ∑ i : Fin m, α i * x_i` on `{0, 1}^m` is equivalent to an integer
linear threshold function `T ≤ ∑ i : Fin m, W i * x_i` whose integer weights and threshold satisfy
`|W i|, |T| ≤ (m + 1) * (m + 1)!`. This is used in `MurogaLTF.lean` and `AHATCircuits.lean` for
**Theorem 3** (`AHAT ⊆ TC⁰`, `main.tex:637-639`).
-/

public section

namespace Papers.arxiv_2509_24024

private theorem abs_det_le_factorial {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (hA : ∀ i j, |A i j| ≤ 1) :
    |A.det| ≤ (n.factorial : ℤ) := by
  rw [Matrix.det_apply]
  calc |∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ • ∏ i, A (σ i) i|
      ≤ ∑ σ : Equiv.Perm (Fin n), |Equiv.Perm.sign σ • ∏ i, A (σ i) i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin n), (1 : ℤ) := by
        refine Finset.sum_le_sum fun σ _ => ?_
        have hprod : |∏ i : Fin n, A (σ i) i| = ∏ i : Fin n, |A (σ i) i| :=
          map_prod absHom _ _
        have hle1 : |∏ i : Fin n, A (σ i) i| ≤ 1 := by
          rw [hprod]
          have haux : ∀ s : Finset (Fin n),
              0 ≤ (∏ i ∈ s, |A (σ i) i|) ∧ (∏ i ∈ s, |A (σ i) i|) ≤ 1 := by
            intro s
            induction s using Finset.cons_induction with
            | empty => simp
            | cons a s ha ih =>
              rw [Finset.prod_cons]
              have h1 := hA (σ a) a
              have h2 : 0 ≤ |A (σ a) a| := abs_nonneg _
              exact ⟨mul_nonneg h2 ih.1, by nlinarith⟩
          exact (haux Finset.univ).2
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
        · simpa [h] using hle1
        · simpa [h] using hle1
    _ = (n.factorial : ℤ) := by
        simp [Fintype.card_perm]

private theorem abs_adjugate_le_factorial {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (hA : ∀ i j, |A i j| ≤ 1) (i j : Fin n) :
    |A.adjugate i j| ≤ (n.factorial : ℤ) := by
  rw [Matrix.adjugate_apply]
  refine abs_det_le_factorial _ fun r c => ?_
  by_cases hr : r = j
  · subst hr
    simp only [Matrix.updateRow_self]
    by_cases hc : c = i
    · subst hc; simp [Pi.single_eq_same]
    · simp [Pi.single_eq_of_ne hc]
  · simp [Matrix.updateRow_ne hr, hA r c]

private def augVec {m : ℕ} (x : Fin m → Bool) : Fin (m + 1) → ℤ :=
  Fin.snoc (fun i : Fin m => if x i then 1 else 0) (-1)

private theorem abs_augVec_le_one {m : ℕ} (x : Fin m → Bool) (k : Fin (m + 1)) :
    |augVec x k| ≤ 1 := by
  refine Fin.lastCases ?_ (fun i => ?_) k
  · simp [augVec]
  · simp only [augVec, Fin.snoc_castSucc]
    cases x i <;> decide

private theorem augVec_dot_eq_zero_imp_zero {m : ℕ} (d : Fin (m + 1) → ℝ)
    (hd : ∀ x : Fin m → Bool, (∑ k, d k * (augVec x k : ℝ)) = 0) : d = 0 := by
  have h0 : d (Fin.last m) = 0 := by
    have h := hd (fun _ => false)
    rw [Fin.sum_univ_castSucc] at h
    simp only [augVec, Fin.snoc_castSucc, Fin.snoc_last, Bool.false_eq_true, ↓reduceIte,
      Int.cast_zero, mul_zero, Finset.sum_const_zero, zero_add, Int.cast_neg, Int.cast_one,
      mul_neg, mul_one, neg_eq_zero] at h
    exact h
  funext k
  refine Fin.lastCases h0 (fun i => ?_) k
  have h := hd (fun j => decide (j = i))
  rw [Fin.sum_univ_castSucc] at h
  simp only [augVec, Fin.snoc_castSucc, Fin.snoc_last, Int.cast_neg, Int.cast_one, h0, zero_mul,
    add_zero] at h
  have hsum : (∑ j : Fin m,
      d j.castSucc * (if decide (j = i) = true then (1 : ℤ) else 0 : ℤ)) =
      d i.castSucc := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  rw [hsum] at h
  exact h

/-- **Muroga's theorem (1971)**: every real linear threshold function on `Fin m → Bool` is
equivalent to an integer linear threshold function with integer weights and threshold bounded in
magnitude by `(m + 1) * (m + 1)!`. -/
theorem exists_int_weights_of_real_ltf {m : ℕ} (α : Fin m → ℝ) (θ : ℝ) :
    ∃ (W : Fin m → ℤ) (T : ℤ),
      (∀ i, |W i| ≤ ((m + 1) * (m + 1).factorial : ℤ)) ∧
      |T| ≤ ((m + 1) * (m + 1).factorial : ℤ) ∧
      ∀ x : Fin m → Bool,
        (θ < ∑ i, α i * (if x i then (1 : ℝ) else 0)) ↔
          (T ≤ ∑ i, W i * (if x i then (1 : ℤ) else 0)) := by
  classical
  let evalR (x : Fin m → Bool) : ℝ := ∑ i, α i * (if x i then (1 : ℝ) else 0)
  let P : Finset (Fin m → Bool) := Finset.univ.filter fun x => θ < evalR x
  let Q : Finset (Fin m → Bool) := Finset.univ.filter fun x => evalR x ≤ θ
  by_cases hP : P = ∅
  · refine ⟨0, 1, fun _ => by positivity, by
      have : (1 : ℤ) ≤ ((m + 1) * (m + 1).factorial : ℤ) := by
        exact_mod_cast Nat.mul_pos (Nat.succ_pos m) (Nat.factorial_pos (m + 1))
      simpa using this, fun x => ?_⟩
    have hnot : ¬ θ < evalR x := fun h => by
      have : x ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ x, h⟩
      rw [hP] at this; exact Finset.notMem_empty x this
    change (θ < evalR x) ↔ _
    simp [hnot]
  · by_cases hQ : Q = ∅
    · refine ⟨0, 0, fun _ => by positivity, by positivity, fun x => ?_⟩
      have hpos : θ < evalR x := by
        by_contra hle; push Not at hle
        have : x ∈ Q := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hle⟩
        rw [hQ] at this; exact Finset.notMem_empty x this
      change (θ < evalR x) ↔ _
      simp [hpos]
    · have hPne : P.Nonempty := Finset.nonempty_iff_ne_empty.mpr hP
      let gaps := P.image fun x => evalR x - θ
      have hgaps_ne : gaps.Nonempty := hPne.image _
      let δ : ℝ := gaps.min' hgaps_ne
      have hδ_pos : 0 < δ := by
        obtain ⟨x, hxP, hxδ⟩ := Finset.mem_image.mp (Finset.min'_mem gaps hgaps_ne)
        have hlt : θ < evalR x := (Finset.mem_filter.mp hxP).2
        linarith
      -- Signed constraint vectors `uZ x : Fin (m + 1) → ℤ` in `{-1, 0, 1}`.
      let sgn (x : Fin m → Bool) : ℤ := if θ < evalR x then 1 else -1
      let uZ (x : Fin m → Bool) : Fin (m + 1) → ℤ := fun k => sgn x * augVec x k
      let uR (x : Fin m → Bool) : Fin (m + 1) → ℝ := fun k => (uZ x k : ℝ)
      have huZ_bound : ∀ x k, |uZ x k| ≤ 1 := by
        intro x k
        dsimp only [uZ, sgn]
        split_ifs
        · simpa using abs_augVec_le_one x k
        · simpa [abs_neg] using abs_augVec_le_one x k
      -- Initial feasible point `w0` with `∀ x, 1 ≤ ⟨w0, uR x⟩`.
      let w0 : Fin (m + 1) → ℝ :=
        (2 / δ) • Fin.snoc α (θ + δ / 2)
      have hw0_feas : ∀ x : Fin m → Bool, 1 ≤ ∑ k, w0 k * uR x k := by
        intro x
        have hdot_aug :
            (∑ k, (Fin.snoc α (θ + δ / 2) : Fin (m + 1) → ℝ) k * (augVec x k : ℝ)) =
            evalR x - (θ + δ / 2) := by
          rw [Fin.sum_univ_castSucc]
          simp only [augVec, Fin.snoc_castSucc, Fin.snoc_last, Int.cast_neg, Int.cast_one,
            mul_neg, mul_one, evalR]
          have hcast : ∀ i : Fin m, ((if x i = true then (1 : ℤ) else 0 : ℤ) : ℝ) =
              if x i = true then (1 : ℝ) else 0 := fun i => by cases x i <;> simp
          simp_rw [hcast]
          ring
        have hsum : (∑ k, w0 k * uR x k) =
            (2 / δ) * (sgn x : ℝ) * (evalR x - (θ + δ / 2)) := by
          dsimp only [w0, uR, uZ]
          simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul]
          calc ∑ k, (2 / δ * (Fin.snoc α (θ + δ / 2) : Fin (m + 1) → ℝ) k) *
                ((sgn x : ℝ) * (augVec x k : ℝ))
              = (2 / δ) * (sgn x : ℝ) *
                ∑ k, (Fin.snoc α (θ + δ / 2) : Fin (m + 1) → ℝ) k * (augVec x k : ℝ) := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
            _ = _ := by rw [hdot_aug]
        rw [hsum]
        by_cases hx : θ < evalR x
        · have hxP : x ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩
          have hge : δ ≤ evalR x - θ := Finset.min'_le gaps _ (Finset.mem_image_of_mem _ hxP)
          simp only [sgn, hx, ↓reduceIte, Int.cast_one, mul_one]
          have : δ / 2 ≤ evalR x - (θ + δ / 2) := by linarith
          have hmul : (2 / δ) * (δ / 2) ≤ (2 / δ) * (evalR x - (θ + δ / 2)) :=
            mul_le_mul_of_nonneg_left this (by positivity)
          have h1 : (2 / δ) * (δ / 2) = 1 := by field_simp
          linarith
        · push Not at hx
          simp only [sgn, not_lt.mpr hx, ↓reduceIte, Int.cast_neg, Int.cast_one, mul_neg, mul_one]
          have : δ / 2 ≤ -(evalR x - (θ + δ / 2)) := by linarith
          have hmul : (2 / δ) * (δ / 2) ≤ (2 / δ) * -(evalR x - (θ + δ / 2)) :=
            mul_le_mul_of_nonneg_left this (by positivity)
          have h1 : (2 / δ) * (δ / 2) = 1 := by field_simp
          linarith
      -- Vertex extraction by descending induction on `m + 1 - finrank (span active)`.
      let active (w : Fin (m + 1) → ℝ) : Set (Fin (m + 1) → ℝ) :=
        { v | ∃ x : Fin m → Bool, (∑ k, w k * uR x k) = 1 ∧ uR x = v }
      have hvertex : ∀ (gap : ℕ) (w : Fin (m + 1) → ℝ),
          (∀ x, 1 ≤ ∑ k, w k * uR x k) →
          (m + 1) - Module.finrank ℝ (Submodule.span ℝ (active w)) ≤ gap →
          ∃ w' : Fin (m + 1) → ℝ,
            (∀ x, 1 ≤ ∑ k, w' k * uR x k) ∧
            Submodule.span ℝ (active w') = ⊤ := by
        intro gap
        induction gap with
        | zero =>
          intro w hw hgap
          have hle : Module.finrank ℝ (Submodule.span ℝ (active w)) ≤ m + 1 := by
            have := Submodule.finrank_le (Submodule.span ℝ (active w))
            simpa [Module.finrank_fin_fun] using this
          have hge : m + 1 ≤ Module.finrank ℝ (Submodule.span ℝ (active w)) := by omega
          have heq : Module.finrank ℝ (Submodule.span ℝ (active w)) =
              Module.finrank ℝ (Fin (m + 1) → ℝ) := by
            rw [Module.finrank_fin_fun]; omega
          exact ⟨w, hw, Submodule.eq_top_of_finrank_eq heq⟩
        | succ gap ih =>
          intro w hw hgap
          by_cases htop : Submodule.span ℝ (active w) = ⊤
          · exact ⟨w, hw, htop⟩
          · let V := Submodule.span ℝ (active w)
            have hlt_dim : Module.finrank ℝ V < m + 1 := by
              have := Submodule.finrank_lt htop
              simpa [Module.finrank_fin_fun] using this
            let B := Module.finBasis ℝ V
            let L : (Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin (Module.finrank ℝ V) → ℝ) :=
              { toFun := fun d r => ∑ k, d k * (B r).1 k
                map_add' := fun a b => by
                  funext r; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
                map_smul' := fun c a => by
                  funext r
                  simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc,
                    ← Finset.mul_sum] }
            have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker L) := by
              have hrk := LinearMap.finrank_range_add_finrank_ker L
              have hrle : Module.finrank ℝ (LinearMap.range L) ≤ Module.finrank ℝ V := by
                have := Submodule.finrank_le (LinearMap.range L)
                simpa [Module.finrank_fin_fun] using this
              rw [Module.finrank_fin_fun] at hrk
              omega
            have hker_ne : LinearMap.ker L ≠ ⊥ := by
              intro hbot; rw [hbot, finrank_bot] at hker_pos; omega
            obtain ⟨d0, hd0_ker, hd0_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
            have hd0_orth : ∀ v ∈ V, (∑ k, d0 k * v k) = 0 := by
              intro v hv
              have hv_eq : (⟨v, hv⟩ : V) = ∑ r, B.repr ⟨v, hv⟩ r • B r :=
                (B.sum_repr ⟨v, hv⟩).symm
              have hval : v = ∑ r, B.repr ⟨v, hv⟩ r • (B r).1 := by
                have hcoe : ∀ s : Finset (Fin (Module.finrank ℝ V)),
                    ((∑ r ∈ s, B.repr ⟨v, hv⟩ r • B r : V) : Fin (m + 1) → ℝ) =
                      ∑ r ∈ s, B.repr ⟨v, hv⟩ r • (B r).1 := by
                  intro s
                  induction s using Finset.cons_induction with
                  | empty => rfl
                  | cons a s ha ih =>
                    rw [Finset.sum_cons, Finset.sum_cons, Submodule.coe_add, Submodule.coe_smul, ih]
                exact (congrArg Subtype.val hv_eq).trans (hcoe Finset.univ)
              rw [hval]
              simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_eq_zero fun r _ => ?_
              have hLr : (∑ k, d0 k * (B r).1 k) = 0 := congrFun hd0_ker r
              calc ∑ k, d0 k * (B.repr ⟨v, hv⟩ r * (B r).1 k)
                  = B.repr ⟨v, hv⟩ r * ∑ k, d0 k * (B r).1 k := by
                    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
                _ = 0 := by rw [hLr, mul_zero]
            have hex_nz : ∃ x : Fin m → Bool, (∑ k, d0 k * uR x k) ≠ 0 := by
              by_contra hall
              push Not at hall
              apply hd0_ne
              refine augVec_dot_eq_zero_imp_zero d0 fun x => ?_
              have hx := hall x
              have hfac : (∑ k, d0 k * uR x k) =
                  (sgn x : ℝ) * ∑ k, d0 k * (augVec x k : ℝ) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun k _ => by
                  dsimp only [uR, uZ]; push_cast; ring
              rw [hfac] at hx
              have hsne : (sgn x : ℝ) ≠ 0 := by
                dsimp only [sgn]; split_ifs <;> norm_num
              exact (mul_eq_zero.mp hx).resolve_left hsne
            obtain ⟨x1, hx1_ne⟩ := hex_nz
            let d : Fin (m + 1) → ℝ := if 0 < ∑ k, d0 k * uR x1 k then -d0 else d0
            have hd_orth : ∀ v ∈ V, (∑ k, d k * v k) = 0 := by
              intro v hv
              dsimp only [d]
              split_ifs
              · simp [neg_mul, Finset.sum_neg_distrib, hd0_orth v hv]
              · exact hd0_orth v hv
            have hd_neg_ex : ∃ x : Fin m → Bool, (∑ k, d k * uR x k) < 0 := by
              refine ⟨x1, ?_⟩
              dsimp only [d]
              split_ifs with hpos
              · simp [neg_mul, Finset.sum_neg_distrib, hpos]
              · exact lt_of_le_of_ne (not_lt.mp hpos) hx1_ne
            let Neg : Finset (Fin m → Bool) :=
              Finset.univ.filter fun x => (∑ k, d k * uR x k) < 0
            have hNeg_ne : Neg.Nonempty := by
              obtain ⟨x, hx⟩ := hd_neg_ex
              exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩
            let ratio (x : Fin m → Bool) : ℝ :=
              ((∑ k, w k * uR x k) - 1) / (-(∑ k, d k * uR x k))
            obtain ⟨xstar, hxstar_mem, hxstar_min⟩ := Neg.exists_min_image ratio hNeg_ne
            have hxstar_neg : (∑ k, d k * uR xstar k) < 0 := (Finset.mem_filter.mp hxstar_mem).2
            let t0 : ℝ := ratio xstar
            have ht0_nonneg : 0 ≤ t0 :=
              div_nonneg (sub_nonneg.mpr (hw xstar)) (by linarith)
            let w' : Fin (m + 1) → ℝ := w + t0 • d
            have hw'_dot : ∀ x, (∑ k, w' k * uR x k) =
                (∑ k, w k * uR x k) + t0 * (∑ k, d k * uR x k) := by
              intro x
              simp only [w', Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
                Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
            have hw'_feas : ∀ x, 1 ≤ ∑ k, w' k * uR x k := by
              intro x
              rw [hw'_dot x]
              by_cases hxneg : (∑ k, d k * uR x k) < 0
              · have hxN : x ∈ Neg := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxneg⟩
                have hle : t0 ≤ ratio x := hxstar_min x hxN
                have hpos_den : 0 < -(∑ k, d k * uR x k) := by linarith
                have hmul := (le_div_iff₀ hpos_den).mp hle
                linarith
              · have hnn : 0 ≤ ∑ k, d k * uR x k := not_lt.mp hxneg
                have := mul_nonneg ht0_nonneg hnn
                linarith [hw x]
            have hact_sub : active w ⊆ active w' := by
              rintro v ⟨x, hx1, rfl⟩
              refine ⟨x, ?_, rfl⟩
              rw [hw'_dot x, hx1, hd_orth (uR x) (Submodule.subset_span ⟨x, hx1, rfl⟩),
                mul_zero, add_zero]
            have hxstar_act : uR xstar ∈ active w' := by
              refine ⟨xstar, ?_, rfl⟩
              rw [hw'_dot xstar]
              have hd_ne : (∑ k, d k * uR xstar k) ≠ 0 := by linarith
              dsimp only [t0, ratio]
              field_simp [hd_ne]
              ring
            have hxstar_notV : uR xstar ∉ V := by
              intro hmem
              have := hd_orth (uR xstar) hmem
              linarith
            have hV_lt : V < Submodule.span ℝ (active w') :=
              lt_of_le_of_ne (Submodule.span_mono hact_sub) fun heq =>
                hxstar_notV (heq ▸ Submodule.subset_span hxstar_act)
            have hdim_lt : Module.finrank ℝ (Submodule.span ℝ (active w)) <
                Module.finrank ℝ (Submodule.span ℝ (active w')) :=
              Submodule.finrank_lt_finrank_of_lt hV_lt
            exact ih w' hw'_feas (by omega)
      obtain ⟨wV, hwV_feas, hwV_top⟩ := hvertex (m + 1) w0 hw0_feas (by omega)
      -- Extract `m + 1` linearly independent active rows spanning `ℝ^(m+1)`.
      obtain ⟨S, hS_sub, hS_span, hS_li⟩ := exists_linearIndependent ℝ (active wV)
      have hS_top : Submodule.span ℝ S = ⊤ := hS_span.trans hwV_top
      let bS : Module.Basis S ℝ (Fin (m + 1) → ℝ) :=
        Module.Basis.mk hS_li (by rw [Subtype.range_coe_subtype]; exact le_of_eq hS_top.symm)
      have hS_finite : S.Finite :=
        (Set.finite_range uR).subset (hS_sub.trans fun _ ⟨x, _, hx⟩ => ⟨x, hx⟩)
      let _ : Fintype S := hS_finite.fintype
      have hS_card : Fintype.card S = m + 1 := by
        have := Module.finrank_eq_card_basis bS
        rw [Module.finrank_fin_fun] at this
        exact this.symm
      let eS : Fin (m + 1) ≃ S := (Fintype.equivFinOfCardEq hS_card).symm
      have hxs_ex : ∀ r : Fin (m + 1),
          ∃ x : Fin m → Bool, (∑ k, wV k * uR x k) = 1 ∧ uR x = (eS r).1 := fun r =>
        hS_sub (eS r).2
      choose xs hxs_one hxs_eq using hxs_ex
      let MZ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ := fun r k => uZ (xs r) k
      let MR : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := MZ.map (Int.castRingHom ℝ)
      have hMR_entry : ∀ r k, MR r k = (eS r).1 k := fun r k => by
        change (uZ (xs r) k : ℝ) = (eS r).1 k
        exact congrFun (hxs_eq r) k
      let bFin : Module.Basis (Fin (m + 1)) ℝ (Fin (m + 1) → ℝ) := bS.reindex eS.symm
      have hbFin_val : ∀ r, bFin r = (eS r).1 := fun r => by
        simp [bFin, bS]
      let N : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
        fun j r => bFin.repr (Pi.single j (1 : ℝ)) r
      have hN_MR : N * MR = 1 := by
        ext j k
        rw [Matrix.mul_apply, Matrix.one_apply]
        dsimp only [N]
        have hrepr := congrFun (bFin.sum_repr (Pi.single j (1 : ℝ))) k
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hbFin_val] at hrepr
        have heq : (∑ r : Fin (m + 1), bFin.repr (Pi.single j (1 : ℝ)) r * MR r k) =
            ∑ r : Fin (m + 1), bFin.repr (Pi.single j (1 : ℝ)) r * (eS r).1 k :=
          Finset.sum_congr rfl fun r _ => by rw [hMR_entry]
        rw [heq, hrepr]
        by_cases hjk : j = k
        · subst hjk; simp
        · simp [hjk]
      have hMR_det_ne : MR.det ≠ 0 := by
        intro hdet0
        have h1 : (N * MR).det = 1 := by rw [hN_MR, Matrix.det_one]
        rw [Matrix.det_mul, hdet0, mul_zero] at h1
        exact zero_ne_one h1
      have hMR_mul : MR.mulVec wV = fun _ => 1 := by
        funext r
        have h := hxs_one r
        change (∑ k, (uZ (xs r) k : ℝ) * wV k) = 1
        simpa [uR, mul_comm] using h
      have hadj_mul : MR.det • wV = MR.adjugate.mulVec (fun _ => 1) := by
        have h := Matrix.adjugate_mul MR
        have hmv := congrArg (fun M => M.mulVec wV) h
        simp only [← Matrix.mulVec_mulVec, hMR_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at hmv
        exact hmv.symm
      have hMZ_det_cast : (MZ.det : ℝ) = MR.det :=
        RingHom.map_det (Int.castRingHom ℝ) MZ
      have hMZ_adj_cast : ∀ i j, (MZ.adjugate i j : ℝ) = MR.adjugate i j := by
        intro i j
        have h := RingHom.map_adjugate (Int.castRingHom ℝ) MZ
        exact congrFun (congrFun h i) j
      let signD : ℤ := if 0 < MZ.det then 1 else -1
      have hsignD_mul : ((signD * MZ.det : ℤ) : ℝ) = |MR.det| := by
        rw [Int.cast_mul, hMZ_det_cast]
        dsimp only [signD]
        split_ifs with hpos
        · have hR : (0 : ℝ) < MR.det := by rw [← hMZ_det_cast]; exact_mod_cast hpos
          simp [abs_of_pos hR]
        · have hneg : MZ.det < 0 := lt_of_le_of_ne (not_lt.mp hpos) (fun h0 => by
            apply hMR_det_ne; rw [← hMZ_det_cast, h0]; simp)
          have hR : MR.det < 0 := by rw [← hMZ_det_cast]; exact_mod_cast hneg
          simp [abs_of_neg hR]
      let wZ : Fin (m + 1) → ℤ := fun k => signD * ∑ r, MZ.adjugate k r
      have hwZ_eq : ∀ k, (wZ k : ℝ) = |MR.det| * wV k := by
        intro k
        have hk := congrFun hadj_mul k
        simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, mul_one] at hk
        dsimp only [wZ]
        push_cast
        simp_rw [hMZ_adj_cast]
        rw [← hk]
        have hsd : (signD : ℝ) * MR.det = |MR.det| := by
          simpa [Int.cast_mul, hMZ_det_cast] using hsignD_mul
        rw [← mul_assoc, hsd]
      have hwZ_bound : ∀ k, |wZ k| ≤ ((m + 1) * (m + 1).factorial : ℤ) := by
        intro k
        dsimp only [wZ]
        have hsign1 : |signD| = 1 := by dsimp only [signD]; split_ifs <;> decide
        rw [abs_mul, hsign1, one_mul]
        calc |∑ r : Fin (m + 1), MZ.adjugate k r|
            ≤ ∑ r : Fin (m + 1), |MZ.adjugate k r| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _r : Fin (m + 1), ((m + 1).factorial : ℤ) :=
              Finset.sum_le_sum fun r _ =>
                abs_adjugate_le_factorial MZ (fun a b => huZ_bound (xs a) b) k r
          _ = ((m + 1) * (m + 1).factorial : ℤ) := by simp
      let W : Fin m → ℤ := fun i => wZ i.castSucc
      let T : ℤ := wZ (Fin.last m)
      refine ⟨W, T, fun i => hwZ_bound i.castSucc, hwZ_bound (Fin.last m), fun x => ?_⟩
      have hpos_det : 0 < |MR.det| := abs_pos.mpr hMR_det_ne
      have hdot_pos : 0 < ∑ k, (wZ k : ℝ) * uR x k := by
        have h1 : (∑ k, (wZ k : ℝ) * uR x k) = |MR.det| * ∑ k, wV k * uR x k := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by rw [hwZ_eq k]; ring
        rw [h1]
        exact mul_pos hpos_det (lt_of_lt_of_le zero_lt_one (hwV_feas x))
      have hdot_int : (0 : ℤ) < ∑ k, wZ k * uZ x k := by
        have hcast : ((∑ k, wZ k * uZ x k : ℤ) : ℝ) = ∑ k, (wZ k : ℝ) * uR x k := by
          push_cast; rfl
        exact_mod_cast (hcast.symm ▸ hdot_pos)
      have hexpand : (∑ k, wZ k * uZ x k) =
          sgn x * ((∑ i : Fin m, W i * (if x i then (1 : ℤ) else 0)) - T) := by
        rw [Fin.sum_univ_castSucc]
        simp only [uZ, augVec, Fin.snoc_castSucc, Fin.snoc_last, mul_neg, mul_one, W, T]
        rw [mul_sub, Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl fun i _ => by ring
        · ring
      rw [hexpand] at hdot_int
      by_cases hx : θ < evalR x
      · simp only [evalR, hx, true_iff]
        simp only [sgn, hx, ↓reduceIte, one_mul] at hdot_int
        omega
      · simp only [evalR, hx, false_iff, not_le]
        simp only [sgn, hx, ↓reduceIte, neg_mul, one_mul] at hdot_int
        omega

end Papers.arxiv_2509_24024
