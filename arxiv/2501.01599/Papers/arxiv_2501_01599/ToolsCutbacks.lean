module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Emmanuel Pazmiño Pullas, Mark
   Siggers, "Reflexive Digraph Reconfiguration by Orientation Strings", arXiv:2501.01599,
   https://arxiv.org/abs/2501.01599. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_01599.CycleStepHelpers
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FinCases

import Mathlib.Tactic.IntervalCases

/-!
# Section 2 Cutback Valley Lifting: Lemma 2.2 (`uptomono`)

This submodule proves `lemma_2_2_uptomono` (`\label{uptomono}`, `main.tex:387-396`) and the
full-segment lifting helper `lift_valley_segment` used by `corollary_2_3_uptomono2`, strictly
inside `namespace Papers.arxiv_2501_01599`.
-/

@[expose] public section

namespace Papers.arxiv_2501_01599

open Finset Function Relation

private theorem hom_of_pushup_valley {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n)
    {x : ZMod m → OrientationSym} {y : ZMod n → OrientationSym}
    (φ : (reflexiveCycle m x).Hom (reflexiveCycle n y))
    (a u v : ℕ) (hu : 1 ≤ u) (huv : u ≤ v) (hv : v < m) (d : ZMod n)
    (hleft : φ ((a + (u - 1) : ℕ) : ZMod m) = d + 1)
    (hright : φ ((a + (v + 1) : ℕ) : ZMod m) = d + 1)
    (hval : ∀ k, u ≤ k → k ≤ v → φ ((a + k : ℕ) : ZMod m) = d) :
    ∃ φ' : (reflexiveCycle m x).Hom (reflexiveCycle n y),
      (∀ k, u ≤ k → k ≤ v → φ' ((a + k : ℕ) : ZMod m) = d + 1) ∧
      (∀ i : ZMod m, (¬ ∃ k, u ≤ k ∧ k ≤ v ∧ i = ((a + k : ℕ) : ZMod m)) → φ' i = φ i) ∧
      IsOneStepUpEdge φ φ' := by
  classical
  let P : ZMod m → Prop := fun i ↦ ∃ k, u ≤ k ∧ k ≤ v ∧ i = ((a + k : ℕ) : ZMod m)
  let f : ZMod m → ZMod n := fun i ↦ if P i then d + 1 else φ i
  have hf_in : ∀ i, P i → f i = d + 1 := fun i hi ↦ by simp only [f, hi, ↓reduceIte]
  have hf_out : ∀ i, ¬ P i → f i = φ i := fun i hi ↦ by simp only [f, hi, ↓reduceIte]
  have hmem : ∀ k, u ≤ k → k ≤ v → P ((a + k : ℕ) : ZMod m) :=
    fun k hku hkv ↦ ⟨k, hku, hkv, rfl⟩
  have hnot_left : ¬ P ((a + (u - 1) : ℕ) : ZMod m) := by
    rintro ⟨k, hku, hkv, hk⟩
    have := zmod_add_nat_inj a (by omega) (by omega) hk
    omega
  have hnot_right : ¬ P ((a + (v + 1) : ℕ) : ZMod m) := by
    rintro ⟨k, hku, hkv, hk⟩
    by_cases hv1 : v + 1 < m
    · have := zmod_add_nat_inj a hv1 (by omega) hk
      omega
    · have hv1_eq : v + 1 = m := by omega
      have hk' : ((a + 0 : ℕ) : ZMod m) = ((a + k : ℕ) : ZMod m) := by
        calc ((a + 0 : ℕ) : ZMod m) = ((a + m : ℕ) : ZMod m) := by simp
          _ = ((a + (v + 1) : ℕ) : ZMod m) := by rw [hv1_eq]
          _ = ((a + k : ℕ) : ZMod m) := hk
      have := zmod_add_nat_inj a (by omega) (by omega) hk'
      omega
  have h_boundary : ∀ i : ZMod m, (P i ∧ ¬ P (i + 1)) ∨ (¬ P i ∧ P (i + 1)) →
      f i = d + 1 ∧ f (i + 1) = d + 1 := by
    intro i hcases
    rcases hcases with ⟨hi, hi1⟩ | ⟨hi, hi1⟩
    · rcases hi with ⟨k, hku, hkv, rfl⟩
      have hi1' : ((a + k : ℕ) : ZMod m) + 1 = ((a + (k + 1) : ℕ) : ZMod m) := by
        push_cast; ring
      have hk_eq : k = v := by
        by_contra hne
        exact hi1 ⟨k + 1, by omega, by omega, hi1'⟩
      have h1 : ((a + k : ℕ) : ZMod m) + 1 = ((a + (v + 1) : ℕ) : ZMod m) := by
        rw [hi1', hk_eq]
      refine ⟨hf_in _ ⟨k, hku, hkv, rfl⟩, ?_⟩
      rw [h1, hf_out _ hnot_right, hright]
    · rcases hi1 with ⟨k, hku, hkv, hk⟩
      have hk_eq : k = u := by
        by_contra hne
        have hi' : i = ((a + (k - 1) : ℕ) : ZMod m) := by
          have : ((a + (k - 1) : ℕ) : ZMod m) + 1 = ((a + k : ℕ) : ZMod m) := by
            have hk1 : k - 1 + 1 = k := by omega
            calc ((a + (k - 1) : ℕ) : ZMod m) + 1
                = ((a + (k - 1 + 1) : ℕ) : ZMod m) := by push_cast; ring
              _ = ((a + k : ℕ) : ZMod m) := by rw [hk1]
          exact add_right_cancel (hk.trans this.symm)
        exact hi ⟨k - 1, by omega, by omega, hi'⟩
      have hi' : i = ((a + (u - 1) : ℕ) : ZMod m) := by
        have : ((a + (u - 1) : ℕ) : ZMod m) + 1 = ((a + u : ℕ) : ZMod m) := by
          have hu1 : u - 1 + 1 = u := by omega
          calc ((a + (u - 1) : ℕ) : ZMod m) + 1
              = ((a + (u - 1 + 1) : ℕ) : ZMod m) := by push_cast; ring
            _ = ((a + u : ℕ) : ZMod m) := by rw [hu1]
        rw [hk_eq] at hk
        exact add_right_cancel (hk.trans this.symm)
      exact ⟨by rw [hi', hf_out _ hnot_left, hleft], hf_in _ ⟨k, hku, hkv, hk⟩⟩
  have hf_hom : ∀ ⦃i j : ZMod m⦄, (reflexiveCycle m x).Adj i j →
      (reflexiveCycle n y).Adj (f i) (f j) := by
    intro i j hij
    simp only [reflexiveCycle_adj] at hij
    rcases hij with rfl | ⟨rfl, hx⟩ | ⟨rfl, hx⟩
    · exact reflexiveCycle_isReflexive n y _
    · by_cases hi : P i <;> by_cases hi1 : P (i + 1)
      · rw [hf_in _ hi, hf_in _ hi1]; exact reflexiveCycle_isReflexive n y _
      · obtain ⟨h1, h2⟩ := h_boundary i (.inl ⟨hi, hi1⟩)
        rw [h1, h2]; exact reflexiveCycle_isReflexive n y _
      · obtain ⟨h1, h2⟩ := h_boundary i (.inr ⟨hi, hi1⟩)
        rw [h1, h2]; exact reflexiveCycle_isReflexive n y _
      · rw [hf_out _ hi, hf_out _ hi1]
        exact φ.map_rel (.inr (.inl ⟨rfl, hx⟩))
    · by_cases hj : P j <;> by_cases hj1 : P (j + 1)
      · rw [hf_in _ hj, hf_in _ hj1]; exact reflexiveCycle_isReflexive n y _
      · obtain ⟨h1, h2⟩ := h_boundary j (.inl ⟨hj, hj1⟩)
        rw [h1, h2]; exact reflexiveCycle_isReflexive n y _
      · obtain ⟨h1, h2⟩ := h_boundary j (.inr ⟨hj, hj1⟩)
        rw [h1, h2]; exact reflexiveCycle_isReflexive n y _
      · rw [hf_out _ hj, hf_out _ hj1]
        exact φ.map_rel (.inr (.inr ⟨rfl, hx⟩))
  let φ' : (reflexiveCycle m x).Hom (reflexiveCycle n y) := ⟨f, @hf_hom⟩
  have hφ'_apply : ∀ i, φ' i = f i := fun _ ↦ rfl
  have hpush : IsOneStepUpEdge φ φ' := by
    refine lemma_2_1_pushup (by omega) (by omega) φ φ' (a + u) (v - u + 1) (by omega) (by omega)
      d (fun k hk ↦ ?_) (fun k hk ↦ ?_) (fun i hi ↦ ?_)
    · have : ((a + u + k : ℕ) : ZMod m) = ((a + (u + k) : ℕ) : ZMod m) := by ring_nf
      rw [this]; exact hval (u + k) (by omega) (by omega)
    · have hk' : P ((a + u + k : ℕ) : ZMod m) :=
        ⟨u + k, by omega, by omega, by push_cast; ring⟩
      rw [hφ'_apply, hf_in _ hk']
    · have hnot : ¬ P i := by
        rintro ⟨k, hku, hkv, rfl⟩
        exact hi ⟨k - u, by omega, by
          have : u + (k - u) = k := by omega
          calc ((a + k : ℕ) : ZMod m)
              = ((a + (u + (k - u)) : ℕ) : ZMod m) := by rw [this]
            _ = ((a + u : ℕ) : ZMod m) + ((k - u : ℕ) : ZMod m) := by push_cast; ring⟩
      rw [hφ'_apply, hf_out _ hnot]
  exact ⟨φ', fun k hku hkv ↦ by rw [hφ'_apply, hf_in _ (hmem k hku hkv)],
    fun i hi ↦ by rw [hφ'_apply, hf_out _ hi], hpush⟩

/-- Internal helper proving up-edge reachability to constant `φ(c_a)` across any valley segment
`c_a ... c_{a + len}` with `2 ≤ len ≤ m` (`sum = 0`, strict negative proper prefixes). -/
theorem lift_valley_segment {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n)
    {x : ZMod m → OrientationSym} {y : ZMod n → OrientationSym}
    (a len : ℕ) (hlen2 : 2 ≤ len) (hlenm : len ≤ m)
    (φ : (reflexiveCycle m x).Hom (reflexiveCycle n y))
    (hsum0 : (∑ t ∈ Finset.range len,
      cycleStepSign (φ ((a + t : ℕ) : ZMod m)) (φ ((a + t + 1 : ℕ) : ZMod m))) = 0)
    (hneg : ∀ k, 1 ≤ k → k < len →
      (∑ t ∈ Finset.range k,
        cycleStepSign (φ ((a + t : ℕ) : ZMod m)) (φ ((a + t + 1 : ℕ) : ZMod m))) < 0) :
    ∃ φ' : (reflexiveCycle m x).Hom (reflexiveCycle n y),
      Relation.ReflTransGen (fun p q ↦ IsUpEdge p q) φ φ' ∧
      (∀ k ≤ len, φ' ((a + k : ℕ) : ZMod m) = φ (a : ZMod m)) ∧
      (∀ i : ZMod m, (¬ ∃ k, 1 ≤ k ∧ k < len ∧ i = ((a + k : ℕ) : ZMod m)) → φ' i = φ i) := by
  let S : ((reflexiveCycle m x).Hom (reflexiveCycle n y)) → ℕ → ℤ :=
    fun ψ k ↦ ∑ t ∈ Finset.range k,
      cycleStepSign (ψ ((a + t : ℕ) : ZMod m)) (ψ ((a + t + 1 : ℕ) : ZMod m))
  have hS_def : ∀ ψ k, S ψ k = ∑ t ∈ Finset.range k,
      cycleStepSign (ψ ((a + t : ℕ) : ZMod m)) (ψ ((a + t + 1 : ℕ) : ZMod m)) := fun _ _ ↦ rfl
  let pot : ((reflexiveCycle m x).Hom (reflexiveCycle n y)) → ℕ :=
    fun ψ ↦ ∑ k ∈ Finset.range (len + 1), (-S ψ k).natAbs
  have hpot_def : ∀ ψ, pot ψ = ∑ k ∈ Finset.range (len + 1), (-S ψ k).natAbs := fun _ ↦ rfl
  have hmain : ∀ N : ℕ, ∀ ψ : (reflexiveCycle m x).Hom (reflexiveCycle n y),
      pot ψ ≤ N →
      S ψ len = 0 →
      (∀ k, 1 ≤ k → k < len → S ψ k < 0) →
      ∃ ψ' : (reflexiveCycle m x).Hom (reflexiveCycle n y),
        Relation.ReflTransGen (fun p q ↦ IsUpEdge p q) ψ ψ' ∧
        (∀ k ≤ len, ψ' ((a + k : ℕ) : ZMod m) = ψ (a : ZMod m)) ∧
        (∀ i : ZMod m, (¬ ∃ k, 1 ≤ k ∧ k < len ∧ i = ((a + k : ℕ) : ZMod m)) → ψ' i = ψ i) := by
    intro N
    induction N with
    | zero =>
      intro ψ hpot _ hnegψ
      exfalso
      have h1 : (-S ψ 1).natAbs ≤ pot ψ :=
        Finset.single_le_sum (f := fun k ↦ (-S ψ k).natAbs) (a := 1)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega))
      have hneg1 := hnegψ 1 (by omega) (by omega)
      omega
    | succ N ih =>
      intro ψ hpot hS0 hnegψ
      let vals : Finset ℕ := (Finset.range (len + 1)).image (fun k ↦ (-S ψ k).natAbs)
      have hvals_ne : vals.Nonempty := ⟨(-S ψ 0).natAbs, Finset.mem_image.mpr
        ⟨0, Finset.mem_range.mpr (by omega), rfl⟩⟩
      let M := vals.max' hvals_ne
      have hM1 : 1 ≤ M := by
        have h1mem : (-S ψ 1).natAbs ∈ vals :=
          Finset.mem_image.mpr ⟨1, Finset.mem_range.mpr (by omega), rfl⟩
        have := Finset.le_max' vals _ h1mem
        have := hnegψ 1 (by omega) (by omega)
        omega
      have hS_le : ∀ k ≤ len, S ψ k ≤ 0 := by
        intro k hk
        rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hkpos
        · simp [S]
        · rcases eq_or_lt_of_le hk with hkl | hklt
          · rw [hkl]; exact hS0.le
          · exact (hnegψ k hkpos hklt).le
      have hS_ge : ∀ k ≤ len, -(M : ℤ) ≤ S ψ k := by
        intro k hk
        have hkmem : (-S ψ k).natAbs ∈ vals :=
          Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), rfl⟩
        have hle := Finset.le_max' vals _ hkmem
        have := hS_le k hk
        omega
      obtain ⟨k₀, hk₀_mem, hk₀_eq⟩ := Finset.mem_image.mp (Finset.max'_mem vals hvals_ne)
      rw [Finset.mem_range] at hk₀_mem
      have hSk₀ : S ψ k₀ = -(M : ℤ) := by have := hS_le k₀ (by omega); omega
      have hk₀_pos : 1 ≤ k₀ := by
        by_contra h0; have hk0 : k₀ = 0 := by omega
        rw [hk0] at hSk₀; simp [S] at hSk₀; omega
      have hk₀_lt : k₀ < len := by
        by_contra hlen_le; have hkl : k₀ = len := by omega
        rw [hkl, hS0] at hSk₀; omega
      let leftSet : Finset ℕ := (Finset.range (k₀ + 1)).filter fun j ↦ S ψ j ≠ -(M : ℤ)
      have hleft_ne : leftSet.Nonempty := ⟨0, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), by simp [S]; omega⟩⟩
      let u0 := leftSet.max' hleft_ne
      have hu0_mem : u0 ∈ Finset.range (k₀ + 1) ∧ S ψ u0 ≠ -(M : ℤ) :=
        Finset.mem_filter.mp (Finset.max'_mem leftSet hleft_ne)
      have hu0_lt : u0 < k₀ := by
        have hle : u0 ≤ k₀ := by have := Finset.mem_range.mp hu0_mem.1; omega
        by_contra hnot
        have heq : u0 = k₀ := by omega
        rw [heq] at hu0_mem
        exact hu0_mem.2 hSk₀
      let u := u0 + 1
      let rightSet : Finset ℕ := (Finset.Icc k₀ len).filter fun j ↦ S ψ j ≠ -(M : ℤ)
      have hright_ne : rightSet.Nonempty := ⟨len, Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, by rw [hS0]; omega⟩⟩
      let v1 := rightSet.min' hright_ne
      have hv1_mem : v1 ∈ Finset.Icc k₀ len ∧ S ψ v1 ≠ -(M : ℤ) :=
        Finset.mem_filter.mp (Finset.min'_mem rightSet hright_ne)
      have hv1_gt : k₀ < v1 := by
        have hge : k₀ ≤ v1 := (Finset.mem_Icc.mp hv1_mem.1).1
        by_contra hnot
        have heq : v1 = k₀ := by omega
        rw [heq] at hv1_mem
        exact hv1_mem.2 hSk₀
      let v := v1 - 1
      have hv1_le : v1 ≤ len := (Finset.mem_Icc.mp hv1_mem.1).2
      have hS_const : ∀ k, u ≤ k → k ≤ v → S ψ k = -(M : ℤ) := by
        intro k hku hkv
        by_contra hne
        rcases le_or_gt k k₀ with hle | hgt
        · have hmem : k ∈ leftSet := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hne⟩
          have hle2 : k ≤ u0 := Finset.le_max' leftSet k hmem
          omega
        · have hmem : k ∈ rightSet := Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hne⟩
          have hle2 : v1 ≤ k := Finset.min'_le rightSet k hmem
          omega
      have hstep_diff : ∀ t,
          S ψ (t + 1) - S ψ t = cycleStepSign (ψ ((a + t : ℕ) : ZMod m))
            (ψ ((a + t + 1 : ℕ) : ZMod m)) := fun t ↦ by simp only [S, Finset.sum_range_succ]; ring
      have hstep_mem : ∀ t,
          cycleStepSign (ψ ((a + t : ℕ) : ZMod m)) (ψ ((a + t + 1 : ℕ) : ZMod m)) = 0 ∨
          cycleStepSign (ψ ((a + t : ℕ) : ZMod m)) (ψ ((a + t + 1 : ℕ) : ZMod m)) = 1 ∨
          cycleStepSign (ψ ((a + t : ℕ) : ZMod m)) (ψ ((a + t + 1 : ℕ) : ZMod m)) = -1 := by
        intro t
        have := cycleStepSign_hom_mem hn ψ ((a + t : ℕ) : ZMod m)
        simpa [Nat.cast_add, add_assoc] using this
      have hSu0 : S ψ u0 = -(M : ℤ) + 1 := by
        have hd := hstep_diff u0; have hm0 := hstep_mem u0
        have hSu : S ψ (u0 + 1) = -(M : ℤ) := hS_const u le_rfl (by omega)
        have hge0 := hS_ge u0 (by omega); have hne0 := hu0_mem.2
        rcases hm0 with h | h | h <;> omega
      have hSv1 : S ψ v1 = -(M : ℤ) + 1 := by
        have h1 : v + 1 = v1 := by omega
        have hd := hstep_diff v; have hm0 := hstep_mem v
        have hSv : S ψ v = -(M : ℤ) := hS_const v (by omega) le_rfl
        have hge1 := hS_ge v1 hv1_le; have hne1 := hv1_mem.2
        rw [h1] at hd; rcases hm0 with h | h | h <;> omega
      have hS_cast : ∀ f k, (S f k : ZMod n) = ∑ t ∈ Finset.range k,
          (cycleStepSign (f ((a + t : ℕ) : ZMod m))
            (f ((a + t + 1 : ℕ) : ZMod m)) : ZMod n) :=
        fun f k ↦ by simp [S]
      let d : ZMod n := ψ (a : ZMod m) + ((-(M : ℤ) : ℤ) : ZMod n)
      have hev_left : ψ ((a + (u - 1) : ℕ) : ZMod m) = d + 1 := by
        rw [hom_prefix_eval hn ψ a (u - 1), ← hS_cast, show u - 1 = u0 by omega, hSu0]
        push_cast [d]; ring
      have hev_right : ψ ((a + (v + 1) : ℕ) : ZMod m) = d + 1 := by
        rw [hom_prefix_eval hn ψ a (v + 1), ← hS_cast, show v + 1 = v1 by omega, hSv1]
        push_cast [d]; ring
      have hev_val : ∀ k, u ≤ k → k ≤ v → ψ ((a + k : ℕ) : ZMod m) = d := by
        intro k hku hkv
        rw [hom_prefix_eval hn ψ a k, ← hS_cast, hS_const k hku hkv]
      obtain ⟨ψ₁, hψ₁_in, hψ₁_out, hψ₁_up⟩ := hom_of_pushup_valley hm hn ψ a u v (by omega)
        (by omega) (by omega) d hev_left hev_right hev_val
      have hψ₁_out_k : ∀ k ≤ len, ¬ (u ≤ k ∧ k ≤ v) →
          ψ₁ ((a + k : ℕ) : ZMod m) = ψ ((a + k : ℕ) : ZMod m) := by
        intro k hk hnot
        refine hψ₁_out _ ?_
        rintro ⟨k', hku', hkv', hk'⟩
        by_cases hkm : k < m
        · have := zmod_add_nat_inj a hkm (by omega) hk'
          subst this; exact hnot ⟨hku', hkv'⟩
        · have hk_eq_m : k = m := by omega
          have hk0 : ((a + 0 : ℕ) : ZMod m) = ((a + k' : ℕ) : ZMod m) := by
            calc ((a + 0 : ℕ) : ZMod m) = ((a + m : ℕ) : ZMod m) := by simp
              _ = ((a + k : ℕ) : ZMod m) := by rw [hk_eq_m]
              _ = ((a + k' : ℕ) : ZMod m) := hk'
          have := zmod_add_nat_inj a (by omega) (by omega) hk0
          omega
      have hSψ₁_in : ∀ k, u ≤ k → k ≤ v → S ψ₁ k = S ψ k + 1 := by
        intro k hku hkv
        induction k with
        | zero => omega
        | succ k ihk =>
          have h1 : S ψ₁ (k + 1) = S ψ₁ k +
              cycleStepSign (ψ₁ ((a + k : ℕ) : ZMod m)) (ψ₁ ((a + k + 1 : ℕ) : ZMod m)) := by
            simp [S, Finset.sum_range_succ]
          have h2 : S ψ (k + 1) = S ψ k +
              cycleStepSign (ψ ((a + k : ℕ) : ZMod m)) (ψ ((a + k + 1 : ℕ) : ZMod m)) := by
            simp [S, Finset.sum_range_succ]
          have hnext : ((a + k + 1 : ℕ) : ZMod m) = ((a + (k + 1) : ℕ) : ZMod m) := by ring_nf
          by_cases hku_eq : k + 1 = u
          · have hnot : ¬ (u ≤ k ∧ k ≤ v) := by omega
            have hS_prev : S ψ₁ k = S ψ k := by
              rw [hS_def, hS_def]
              refine Finset.sum_congr rfl fun t ht ↦ ?_
              rw [Finset.mem_range] at ht
              have ht1 : ¬ (u ≤ t ∧ t ≤ v) := by omega
              have ht2 : ¬ (u ≤ t + 1 ∧ t + 1 ≤ v) := by omega
              have ht3 : ((a + t + 1 : ℕ) : ZMod m) = ((a + (t + 1) : ℕ) : ZMod m) := by ring_nf
              rw [hψ₁_out_k t (by omega) ht1, ht3, hψ₁_out_k (t + 1) (by omega) ht2]
            have hleft' : ψ₁ ((a + k : ℕ) : ZMod m) = d + 1 := by
              rw [hψ₁_out_k k (by omega) hnot, show k = u - 1 by omega, hev_left]
            have hright1 : ψ₁ ((a + k + 1 : ℕ) : ZMod m) = d + 1 := by
              rw [hnext]; exact hψ₁_in (k + 1) (by omega) hkv
            have hleft0 : ψ ((a + k : ℕ) : ZMod m) = d + 1 := by
              rw [show k = u - 1 by omega]; exact hev_left
            have hright0 : ψ ((a + k + 1 : ℕ) : ZMod m) = d := by
              rw [hnext]; exact hev_val (k + 1) (by omega) hkv
            rw [h1, h2, hS_prev, hleft', hright1, hleft0, hright0, cycleStepSign_self hn,
              cycleStepSign_pred hn]
            ring
          · have hk_ge_u : u ≤ k := by omega
            have hk_le_v : k ≤ v := by omega
            have hprev := ihk hk_ge_u hk_le_v
            have ha1 := hψ₁_in k hk_ge_u hk_le_v
            have hb1 : ψ₁ ((a + k + 1 : ℕ) : ZMod m) = d + 1 := by
              rw [hnext]; exact hψ₁_in (k + 1) (by omega) hkv
            have ha0 := hev_val k hk_ge_u hk_le_v
            have hb0 : ψ ((a + k + 1 : ℕ) : ZMod m) = d := by
              rw [hnext]; exact hev_val (k + 1) (by omega) hkv
            rw [h1, h2, hprev, ha1, hb1, ha0, hb0, cycleStepSign_self hn, cycleStepSign_self hn]
            ring
      have hSψ₁_out : ∀ k ≤ len, ¬ (u ≤ k ∧ k ≤ v) → S ψ₁ k = S ψ k := by
        intro k hk hnot
        rcases lt_or_ge k u with hlt | hge
        · rw [hS_def, hS_def]
          refine Finset.sum_congr rfl fun t ht ↦ ?_
          rw [Finset.mem_range] at ht
          have ht1 : ¬ (u ≤ t ∧ t ≤ v) := by omega
          have ht2 : ¬ (u ≤ t + 1 ∧ t + 1 ≤ v) := by omega
          have ht3 : ((a + t + 1 : ℕ) : ZMod m) = ((a + (t + 1) : ℕ) : ZMod m) := by ring_nf
          rw [hψ₁_out_k t (by omega) ht1, ht3, hψ₁_out_k (t + 1) (by omega) ht2]
        · have hv_lt : v < k := by omega
          have hS_v1 : S ψ₁ (v + 1) = S ψ (v + 1) := by
            have h1 : S ψ₁ (v + 1) = S ψ₁ v +
                cycleStepSign (ψ₁ ((a + v : ℕ) : ZMod m)) (ψ₁ ((a + v + 1 : ℕ) : ZMod m)) := by
              simp [S, Finset.sum_range_succ]
            have h2 : S ψ (v + 1) = S ψ v +
                cycleStepSign (ψ ((a + v : ℕ) : ZMod m)) (ψ ((a + v + 1 : ℕ) : ZMod m)) := by
              simp [S, Finset.sum_range_succ]
            have hnext : ((a + v + 1 : ℕ) : ZMod m) = ((a + (v + 1) : ℕ) : ZMod m) := by ring_nf
            have hnot_v1 : ¬ (u ≤ v + 1 ∧ v + 1 ≤ v) := by omega
            have hv_eq := hSψ₁_in v (by omega) le_rfl
            have ha1 := hψ₁_in v (by omega) le_rfl
            have hb1 : ψ₁ ((a + v + 1 : ℕ) : ZMod m) = d + 1 := by
              rw [hnext, hψ₁_out_k (v + 1) (by omega) hnot_v1, hev_right]
            have ha0 := hev_val v (by omega) le_rfl
            have hb0 : ψ ((a + v + 1 : ℕ) : ZMod m) = d + 1 := by
              rw [hnext]; exact hev_right
            rw [h1, h2, hv_eq, ha1, hb1, ha0, hb0, cycleStepSign_self hn, cycleStepSign_succ]
            ring
          have hS_from : ∀ d', (v + 1) + d' ≤ len →
              S ψ₁ ((v + 1) + d') = S ψ ((v + 1) + d') := by
            intro d' hd'
            induction d' with
            | zero => simpa using hS_v1
            | succ d' ihd =>
              have h1 : S ψ₁ ((v + 1) + d' + 1) = S ψ₁ ((v + 1) + d') +
                  cycleStepSign (ψ₁ ((a + ((v + 1) + d') : ℕ) : ZMod m))
                    (ψ₁ ((a + ((v + 1) + d') + 1 : ℕ) : ZMod m)) := by
                simp [S, Finset.sum_range_succ]
              have h2 : S ψ ((v + 1) + d' + 1) = S ψ ((v + 1) + d') +
                  cycleStepSign (ψ ((a + ((v + 1) + d') : ℕ) : ZMod m))
                    (ψ ((a + ((v + 1) + d') + 1 : ℕ) : ZMod m)) := by
                simp [S, Finset.sum_range_succ]
              have hnext : ((a + ((v + 1) + d') + 1 : ℕ) : ZMod m) =
                  ((a + ((v + 1) + d' + 1) : ℕ) : ZMod m) := by ring_nf
              have ht1 : ¬ (u ≤ (v + 1) + d' ∧ (v + 1) + d' ≤ v) := by omega
              have ht2 : ¬ (u ≤ (v + 1) + d' + 1 ∧ (v + 1) + d' + 1 ≤ v) := by omega
              have heq_sum : (v + 1) + (d' + 1) = (v + 1) + d' + 1 := by omega
              rw [heq_sum, h1, h2, ihd (by omega), hψ₁_out_k ((v + 1) + d') (by omega) ht1,
                hnext, hψ₁_out_k ((v + 1) + d' + 1) (by omega) ht2]
          obtain ⟨d', hd'⟩ : ∃ d', k = (v + 1) + d' := ⟨k - (v + 1), by omega⟩
          rw [hd']
          exact hS_from d' (by omega)
      have hout₁ : ∀ i : ZMod m,
          (¬ ∃ k, 1 ≤ k ∧ k < len ∧ i = ((a + k : ℕ) : ZMod m)) → ψ₁ i = ψ i := by
        intro i hi
        refine hψ₁_out i ?_
        rintro ⟨k, hku, hkv, rfl⟩
        exact hi ⟨k, by omega, by omega, rfl⟩
      by_cases hM_eq : M = 1
      · refine ⟨ψ₁, .tail .refl hψ₁_up.1, fun k hk ↦ ?_, hout₁⟩
        have hS1 : S ψ₁ k = 0 := by
          rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hkpos
          · simp [S]
          · rcases eq_or_lt_of_le hk with hkl | hklt
            · have hnot : ¬ (u ≤ len ∧ len ≤ v) := by omega
              rw [hkl, hSψ₁_out len le_rfl hnot, hS0]
            · have hSk_lt := hnegψ k hkpos hklt
              have hSk_ge := hS_ge k hk
              have hSk_eq : S ψ k = -1 := by omega
              have hu0_zero : u0 = 0 := by
                by_contra hu0_pos
                have := hnegψ u0 (by omega) (by omega)
                omega
              have hv1_len : v1 = len := by
                by_contra hv1_lt
                have := hnegψ v1 (by omega) (by omega)
                omega
              rw [hSψ₁_in k (by omega) (by omega), hSk_eq]
              ring
        rw [hom_prefix_eval hn ψ₁ a k, ← hS_cast, hS1, Int.cast_zero, add_zero]
        refine hout₁ (a : ZMod m) (fun ⟨t, _ht1, _ht2, ht3⟩ ↦ ?_)
        have ht3' : ((a + 0 : ℕ) : ZMod m) = ((a + t : ℕ) : ZMod m) := by
          simpa using ht3
        have := zmod_add_nat_inj a (by omega) (by omega) ht3'
        omega
      · have hSψ₁_len : S ψ₁ len = 0 := by
          have hnot : ¬ (u ≤ len ∧ len ≤ v) := by omega
          rw [hSψ₁_out len le_rfl hnot, hS0]
        have hSψ₁_neg : ∀ k, 1 ≤ k → k < len → S ψ₁ k < 0 := by
          intro k hk1 hk2
          by_cases hmem : u ≤ k ∧ k ≤ v
          · rw [hSψ₁_in k hmem.1 hmem.2, hS_const k hmem.1 hmem.2]
            omega
          · rw [hSψ₁_out k (by omega) hmem]
            exact hnegψ k hk1 hk2
        have hpot₁ : pot ψ₁ ≤ N := by
          have hsum_le : pot ψ₁ + 1 ≤ pot ψ := by
            have hterm : ∀ k ∈ Finset.range (len + 1),
                (-S ψ₁ k).natAbs ≤ (-S ψ k).natAbs := by
              intro k hk
              rw [Finset.mem_range] at hk
              by_cases hmem : u ≤ k ∧ k ≤ v
              · rw [hSψ₁_in k hmem.1 hmem.2, hS_const k hmem.1 hmem.2]
                omega
              · rw [hSψ₁_out k (by omega) hmem]
            have hk0_lt : (-S ψ₁ k₀).natAbs + 1 ≤ (-S ψ k₀).natAbs := by
              rw [hSψ₁_in k₀ (by omega) (by omega), hSk₀]
              omega
            have hk0_range : k₀ ∈ Finset.range (len + 1) := Finset.mem_range.mpr (by omega)
            have hdecomp := Finset.add_sum_erase (Finset.range (len + 1))
              (fun k ↦ (-S ψ₁ k).natAbs) hk0_range
            have hdecomp0 := Finset.add_sum_erase (Finset.range (len + 1))
              (fun k ↦ (-S ψ k).natAbs) hk0_range
            have hrest : ∑ k ∈ (Finset.range (len + 1)).erase k₀, (-S ψ₁ k).natAbs ≤
                ∑ k ∈ (Finset.range (len + 1)).erase k₀, (-S ψ k).natAbs :=
              Finset.sum_le_sum fun k hk ↦ hterm k (Finset.mem_of_mem_erase hk)
            rw [hpot_def, hpot_def, ← hdecomp, ← hdecomp0]
            omega
          omega
        obtain ⟨ψ', hpath, hconst, hout₂⟩ := ih ψ₁ hpot₁ hSψ₁_len hSψ₁_neg
        refine ⟨ψ', Relation.ReflTransGen.trans (.tail .refl hψ₁_up.1) hpath, fun k hk ↦ ?_,
          fun i hi ↦ ?_⟩
        · rw [hconst k hk]
          refine hout₁ (a : ZMod m) (fun ⟨t, _ht1, _ht2, ht3⟩ ↦ ?_)
          have ht3' : ((a + 0 : ℕ) : ZMod m) = ((a + t : ℕ) : ZMod m) := by
            simpa using ht3
          have := zmod_add_nat_inj a (by omega) (by omega) ht3'
          omega
        · rw [hout₂ i hi, hout₁ i hi]
  exact hmain (pot φ) φ le_rfl hsum0 hneg

/-- **Lemma 2.2 (`\label{uptomono}`, `main.tex:387-396`)**: From any homomorphism `φ` and any
cutback `c_a ... c_{a + len}`, there is a path of up edges in `homGraph` from `φ` to the
homomorphism `φ'` that sets `φ'(c_{a + k}) = φ(c_a)` for all `k ≤ len` and leaves all other
vertices unchanged. -/
theorem lemma_2_2_uptomono {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n)
    {x : ZMod m → OrientationSym} {y : ZMod n → OrientationSym}
    (φ : (reflexiveCycle m x).Hom (reflexiveCycle n y)) (a len : ℕ)
    (hcb : IsCutback φ a len) :
    ∃ φ' : (reflexiveCycle m x).Hom (reflexiveCycle n y),
      Relation.ReflTransGen (fun p q ↦ IsUpEdge p q) φ φ' ∧
      (∀ k ≤ len, φ' ((a + k : ℕ) : ZMod m) = φ (a : ZMod m)) ∧
      (∀ i : ZMod m, (¬ ∃ k, 1 ≤ k ∧ k < len ∧ i = ((a + k : ℕ) : ZMod m)) → φ' i = φ i) :=
  lift_valley_segment hm hn a len hcb.1 (le_of_lt hcb.2.1) φ hcb.2.2.1 hcb.2.2.2

end Papers.arxiv_2501_01599
