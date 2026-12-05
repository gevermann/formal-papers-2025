module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isaac H. Kim, Tuomas Laakkonen, "Any
   Clifford+T circuit can be controlled with constant T-depth overhead", arXiv:2512.24982,
   https://arxiv.org/abs/2512.24982. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_24982.CliffordTCompile

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Controlled `S` Layers (Lemma 5) and Controlled Disjoint `CZ` Layers

This module proves Lemma 5 (`thm:ctrlsdepth`, `controlled_phaseS_layer_depth`) and the
ancilla-free constant-`T`-depth controlled disjoint `CZ` layer construction
(`controlled_cz_pairs_depth`) for `arXiv:2512.24982`.
-/

public section

namespace Papers.arxiv_2512_24982

open Cslib.Quantum Matrix Finset

/-! ### Lemma 5 (`thm:ctrlsdepth`): Controlled `S` layers in constant `T`-depth & `O(k)` count -/

/-- Exact 0-ancilla Clifford+T implementation of `c(S^{\otimes S})` for any subset
`S : Finset (Fin n)` with `T`-depth `≤ 2` and `T`-count `2 * S.card + S.card % 2 ≤ 2 * S.card + 1`
(hence `≤ 42 * S.card` for every `S`!). -/
theorem controlled_phaseS_subset {n : ℕ} (S : Finset (Fin n)) :
    ∃ W : Circuit (n + 1),
      Circuit.IsOver cliffordTGateSet W ∧
      Circuit.matrix W = controlledUnitary (Circuit.matrix (S.toList.map placedS)) ∧
      tDepth W ≤ 2 ∧
      tCount W ≤ 2 * S.card + S.card % 2 := by
  let L : List (Fin n) := S.toList
  have hnd : L.Nodup := Finset.nodup_toList S
  have hlen : L.length = S.card := Finset.length_toList S
  let m : ℕ := L.length
  let C1 : Circuit (n + 1) :=
    L.map fun j ↦ placedCNOT (0 : Fin (n + 1)) j.succ (Fin.succ_ne_zero j).symm
  let C2 : Circuit (n + 1) := (L.map fun j ↦ circuitTdg j.succ).flatten
  let C3 : Circuit (n + 1) := C1
  let C4 : Circuit (n + 1) := (if m % 2 = 1 then [placedT (0 : Fin (n + 1))] else []) ++
    (L.map fun j ↦ placedT j.succ)
  let C5 : Circuit (n + 1) := List.replicate ((m / 2) % 4) (placedS (0 : Fin (n + 1)))
  let W : Circuit (n + 1) := C1 ++ C2 ++ C3 ++ C4 ++ C5
  have hC1_over : Circuit.IsOver cliffordGateSet C1 := by
    intro g hg; obtain ⟨j, _, rfl⟩ := List.mem_map.mp hg; exact placedCNOT_mem_clifford _ _ _
  have hC2_over : Circuit.IsOver cliffordTGateSet C2 := by
    intro g hg; obtain ⟨C, hC, hgC⟩ := List.mem_flatten.mp hg
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hC; exact circuitTdg_isOver _ g hgC
  have hC4_over : Circuit.IsOver cliffordTGateSet C4 := by
    refine isOver_append ?_ (fun g hg ↦ by
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hg; exact placedT_mem_cliffordT _)
    split_ifs
    · exact isOver_cons (placedT_mem_cliffordT _) (isOver_nil _)
    · exact isOver_nil _
  have hC5_over : Circuit.IsOver cliffordGateSet C5 := by
    intro g hg; have := List.eq_of_mem_replicate hg; subst this; exact placedS_mem_clifford _
  refine ⟨W, isOver_append (isOver_append (isOver_append (isOver_append
      (isOver_mono cliffordGateSet_subset_cliffordT hC1_over) hC2_over)
      (isOver_mono cliffordGateSet_subset_cliffordT hC1_over)) hC4_over)
      (isOver_mono cliffordGateSet_subset_cliffordT hC5_over), ?_, ?_, ?_⟩
  · -- Compute exact matrix of `W` directly on every computational basis state!
    let ω : ℂ := Complex.exp (Complex.I * Real.pi / 4)
    let ωi : ℂ := Complex.exp (-(Complex.I * Real.pi / 4))
    have hω_inv : ω * ωi = 1 := by
      simp only [ω, ωi, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    have hC1_mat : ∀ (l : List (Fin n)), l.Nodup → ∀ y x : Fin (n + 1) → Bool,
        (Circuit.matrix (l.map fun j ↦ placedCNOT (0 : Fin (n + 1)) j.succ
          (Fin.succ_ne_zero j).symm) : Matrix _ _ ℂ) y x =
        if y = (fun q ↦ if ∃ j ∈ l, j.succ = q then x q ^^ x 0 else x q) then 1 else 0 := by
      intro l; induction l with
      | nil => intro _ y x; simp [Matrix.one_apply]
      | cons a l ih =>
        intro hnd' y x
        obtain ⟨hanl, hlnd⟩ := List.nodup_cons.mp hnd'
        rw [List.map_cons, Circuit.matrix_cons, Submonoid.coe_mul]
        rw [perm_mul_perm _ _ _ _ (ih hlnd) (placedCNOT_matrix_apply _ _ _)]
        congr 2; funext q
        rw [Function.update_of_ne (Fin.succ_ne_zero a).symm]
        by_cases hqa : q = a.succ
        · subst hqa
          have hnotl : ¬∃ j ∈ l, j.succ = a.succ := fun ⟨j, hjl, hj⟩ ↦
            hanl (Fin.succ_injective _ hj ▸ hjl)
          rw [ite_eq_right hnotl, Function.update_self, ite_eq_left ⟨a, List.mem_cons_self, rfl⟩]
        · rw [Function.update_of_ne hqa]
          have hiff : (∃ j ∈ l, j.succ = q) ↔ (∃ j ∈ a :: l, j.succ = q) := by
            constructor
            · rintro ⟨j, hjl, rfl⟩; exact ⟨j, List.mem_cons_of_mem _ hjl, rfl⟩
            · rintro ⟨j, hj, rfl⟩; rcases List.mem_cons.mp hj with rfl | hjl
              · exact absurd rfl hqa
              · exact ⟨j, hjl, rfl⟩
          exact if_congr hiff rfl rfl
    have hC2_mat : ∀ (l : List (Fin n)) (y x : Fin (n + 1) → Bool),
        (Circuit.matrix ((l.map fun j ↦ circuitTdg j.succ).flatten) : Matrix _ _ ℂ) y x =
        if y = x then (l.map fun j ↦ if x j.succ then ωi else 1).prod else 0 := by
      intro l; induction l with
      | nil => intro y x; simp [Matrix.one_apply]
      | cons a l ih =>
        intro y x
        rw [List.map_cons, List.flatten_cons, Circuit.matrix_append, Submonoid.coe_mul]
        rw [diag_mul_diag _ _ _ _ ih (circuitTdg_matrix_apply a.succ)]
        by_cases hyx : y = x
        · subst hyx; simp [ωi, mul_comm]
        · simp [hyx]
    have hTlist_mat : ∀ (l : List (Fin n)) (y x : Fin (n + 1) → Bool),
        (Circuit.matrix (l.map fun j ↦ placedT j.succ) : Matrix _ _ ℂ) y x =
        if y = x then (l.map fun j ↦ if x j.succ then ω else 1).prod else 0 := by
      intro l; induction l with
      | nil => intro y x; simp [Matrix.one_apply]
      | cons a l ih =>
        intro y x
        rw [List.map_cons, Circuit.matrix_cons, Submonoid.coe_mul]
        rw [diag_mul_diag _ _ _ _ ih (placedT_matrix_apply a.succ)]
        by_cases hyx : y = x
        · subst hyx; simp [ω, mul_comm]
        · simp [hyx]
    have hSrep_mat : ∀ (k : ℕ) (y x : Fin (n + 1) → Bool),
        (Circuit.matrix (List.replicate k (placedS (0 : Fin (n + 1)))) : Matrix _ _ ℂ) y x =
        if y = x then (if x 0 then Complex.I ^ k else 1) else 0 := by
      intro k; induction k with
      | zero => intro y x; simp [Matrix.one_apply]
      | succ k ih =>
        intro y x
        rw [List.replicate_succ, Circuit.matrix_cons, Submonoid.coe_mul]
        rw [diag_mul_diag _ _ _ _ ih (placedS_matrix_apply 0)]
        by_cases hyx : y = x
        · subst hyx; cases y 0 <;> simp [pow_succ]
        · simp [hyx]
    have hC45_mat : ∀ (y x : Fin (n + 1) → Bool),
        (Circuit.matrix (C4 ++ C5) : Matrix _ _ ℂ) y x =
        if y = x then (if x 0 then ω ^ m else 1) * (L.map fun j ↦ if x j.succ then ω else 1).prod
        else 0 := by
      intro y x
      rw [Circuit.matrix_append, Submonoid.coe_mul]
      have hC4_act : ∀ (u v : Fin (n + 1) → Bool), (Circuit.matrix C4 : Matrix _ _ ℂ) u v =
          if u = v then
            (L.map fun j ↦ if v j.succ then ω else 1).prod *
              (if m % 2 = 1 then if v 0 then ω else 1 else 1)
          else 0 := by
        intro u v
        rw [Circuit.matrix_append, Submonoid.coe_mul]
        refine diag_mul_diag _ _
          (fun v' ↦ (L.map fun j ↦ if v' j.succ then ω else 1).prod)
          (fun v' ↦ if m % 2 = 1 then if v' 0 then ω else 1 else 1)
          (hTlist_mat L) (fun u' v' ↦ ?_) u v
        by_cases hm : m % 2 = 1
        · rw [ite_eq_left hm, ite_eq_left hm, Circuit.matrix_cons, Circuit.matrix_nil, one_mul]
          exact placedT_matrix_apply 0 u' v'
        · rw [ite_eq_right hm, ite_eq_right hm]; simp [Matrix.one_apply]
      rw [diag_mul_diag _ _ _ _ (hSrep_mat ((m / 2) % 4)) hC4_act]
      by_cases hyx : y = x
      · subst hyx; simp only [↓reduceIte]
        cases hx0 : y 0
        · simp
        · simp only [↓reduceIte]
          have hpow : Complex.I ^ ((m / 2) % 4) * (if m % 2 = 1 then ω else 1) = ω ^ m := by
            have hI4 : Complex.I ^ ((m / 2) % 4) = Complex.I ^ (m / 2) := by
              conv_rhs => rw [← Nat.div_add_mod (m / 2) 4]
              rw [pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul]
            rw [hI4]
            have hI_eq : Complex.I = ω ^ 2 := by rw [sq]; exact exp_pi_div_four_sq.symm
            rw [hI_eq, ← pow_mul]
            rcases Nat.mod_two_eq_zero_or_one m with hm0 | hm1
            · rw [ite_eq_right (by omega), mul_one]
              congr 1; omega
            · rw [ite_eq_left hm1, ← pow_succ]
              congr 1; omega
          calc Complex.I ^ ((m / 2) % 4) *
                ((L.map fun j ↦ if y j.succ then ω else 1).prod *
                  if m % 2 = 1 then ω else 1)
              = (Complex.I ^ ((m / 2) % 4) * if m % 2 = 1 then ω else 1) *
                  (L.map fun j ↦ if y j.succ then ω else 1).prod := by ring
            _ = ω ^ m * (L.map fun j ↦ if y j.succ then ω else 1).prod := by rw [hpow]
      · simp [hyx]
    have hC123_mat : ∀ (y x : Fin (n + 1) → Bool),
        (Circuit.matrix (C1 ++ C2 ++ C3) : Matrix _ _ ℂ) y x =
        if y = x then (L.map fun j ↦ if x j.succ ^^ x 0 then ωi else 1).prod else 0 := by
      intro y x
      rw [Circuit.matrix_append, Circuit.matrix_append, Submonoid.coe_mul, Submonoid.coe_mul,
        Matrix.mul_apply]
      let f : Fin (n + 1) → Bool := fun q ↦ if ∃ j ∈ L, j.succ = q then x q ^^ x 0 else x q
      have hf_invol : (fun q ↦ if ∃ j ∈ L, j.succ = q then f q ^^ f 0 else f q) = x := by
        have hf0 : f 0 = x 0 := by
          have hno : ¬∃ j ∈ L, j.succ = (0 : Fin (n + 1)) := fun ⟨j, _, h⟩ ↦ Fin.succ_ne_zero j h
          dsimp only [f]; rw [ite_eq_right hno]
        funext q; rw [hf0]
        by_cases hq : ∃ j ∈ L, j.succ = q
        · simp [f, hq]
        · simp [f, hq]
      rw [Finset.sum_eq_single f]
      · rw [hC1_mat L hnd y f, hf_invol, diag_mul_perm _ _ _ _ (hC2_mat L) (hC1_mat L hnd) f x,
          ite_eq_left rfl]
        have hmap : L.map (fun j ↦ if f j.succ then ωi else 1) =
            L.map (fun j ↦ if x j.succ ^^ x 0 then ωi else 1) := by
          refine List.map_congr_left fun j hjL ↦ ?_
          have hmem : ∃ j' ∈ L, j'.succ = j.succ := ⟨j, hjL, rfl⟩
          simp only [f, hmem, ↓reduceIte]
        rw [hmap]
        by_cases hyx : y = x <;> simp [hyx]
      · intro z _ hz
        rw [diag_mul_perm _ _ _ _ (hC2_mat L) (hC1_mat L hnd) z x, ite_eq_right hz, mul_zero]
      · intro h; exact absurd (Finset.mem_univ f) h
    have hSlist_mat : ∀ (l : List (Fin n)) (y x : Fin n → Bool),
        (Circuit.matrix (l.map placedS) : Matrix _ _ ℂ) y x =
        if y = x then (l.map fun j ↦ if x j then Complex.I else 1).prod else 0 := by
      intro l; induction l with
      | nil => intro y x; simp [Matrix.one_apply]
      | cons a l ih =>
        intro y x
        rw [List.map_cons, Circuit.matrix_cons, Submonoid.coe_mul]
        rw [diag_mul_diag _ _ _ _ ih (placedS_matrix_apply a)]
        by_cases hyx : y = x
        · subst hyx; simp [mul_comm]
        · simp [hyx]
    apply Subtype.ext; ext y x
    have hW_eq : W = (C1 ++ C2 ++ C3) ++ (C4 ++ C5) := by simp [W, List.append_assoc]
    rw [hW_eq, Circuit.matrix_append, Submonoid.coe_mul,
      diag_mul_diag _ _ _ _ hC45_mat hC123_mat, controlledUnitary_apply, hSlist_mat]
    have hyx_iff : y = x ↔ (y 0 = x 0 ∧ y ∘ Fin.succ = x ∘ Fin.succ) := by
      constructor
      · intro h; subst h; exact ⟨rfl, rfl⟩
      · rintro ⟨h0, hs⟩; funext i; exact Fin.cases h0 (fun j ↦ congrFun hs j) i
    by_cases hyx : y = x
    · subst hyx
      simp only [↓reduceIte]
      cases hx0 : y 0
      · simp only [Bool.false_eq_true, ↓reduceIte, one_mul, Bool.xor_false]
        -- `∏ (if y j.succ then ω else 1) * ∏ (if y j.succ then ωi else 1) = 1`!
        have hcancel : ∀ l : List (Fin n),
            (l.map fun j ↦ if y j.succ then ω else 1).prod *
            (l.map fun j ↦ if y j.succ then ωi else 1).prod = 1 := by
          intro l; induction l with
          | nil => simp
          | cons a l ih =>
            simp only [List.map_cons, List.prod_cons]
            cases y a.succ
            · simpa using ih
            · calc ω * (l.map fun j ↦ if y j.succ then ω else 1).prod *
                    (ωi * (l.map fun j ↦ if y j.succ then ωi else 1).prod)
                  = (ω * ωi) * ((l.map fun j ↦ if y j.succ then ω else 1).prod *
                      (l.map fun j ↦ if y j.succ then ωi else 1).prod) := by ring
                _ = 1 := by rw [hω_inv, ih, mul_one]
        exact hcancel L
      · simp only [↓reduceIte, Bool.xor_true]
        -- `ω ^ m * ∏ (if y j.succ then ω else 1) * ∏ (if !y j.succ then ωi else 1) = ∏ (if y j.succ
        -- then I else 1)`!
        have hprod_I : ∀ l : List (Fin n),
            ω ^ l.length * (l.map fun j ↦ if y j.succ then ω else 1).prod *
            (l.map fun j ↦ if !y j.succ then ωi else 1).prod =
            (l.map fun j ↦ if y j.succ then Complex.I else 1).prod := by
          intro l; induction l with
          | nil => simp
          | cons a l ih =>
            simp only [List.length_cons, pow_succ, List.map_cons, List.prod_cons]
            cases y a.succ
            · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, one_mul]
              calc ω ^ l.length * ω * (l.map fun j ↦ if y j.succ then ω else 1).prod *
                    (ωi * (l.map fun j ↦ if !y j.succ then ωi else 1).prod)
                  = (ω * ωi) * (ω ^ l.length * (l.map fun j ↦ if y j.succ then ω else 1).prod *
                      (l.map fun j ↦ if !y j.succ then ωi else 1).prod) := by ring
                _ = _ := by rw [hω_inv, one_mul, ih]
            · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, one_mul]
              calc ω ^ l.length * ω * (ω * (l.map fun j ↦ if y j.succ then ω else 1).prod) *
                    (l.map fun j ↦ if !y j.succ then ωi else 1).prod
                  = (ω * ω) * (ω ^ l.length * (l.map fun j ↦ if y j.succ then ω else 1).prod *
                      (l.map fun j ↦ if !y j.succ then ωi else 1).prod) := by ring
                _ = Complex.I * _ := by rw [exp_pi_div_four_sq, ih]
        rw [show m = L.length from rfl]
        exact hprod_I L
    · rw [ite_eq_right hyx]
      by_cases h0 : y 0 = x 0
      · have hs : y ∘ Fin.succ ≠ x ∘ Fin.succ := fun hs ↦ hyx (hyx_iff.mpr ⟨h0, hs⟩)
        rw [ite_eq_left h0]
        cases x 0 <;> simp [hs]
      · rw [ite_eq_right h0]
  · -- Depth bound `≤ 0 + 1 + 0 + 1 + 0 = 2`.
    have hd1 : gateDepth tOnlySet C1 = 0 :=
      gateDepth_eq_zero_of_disjoint hC1_over disjoint_clifford_tOnly
    have hd3 : gateDepth tOnlySet C3 = 0 := hd1
    have hd2 : gateDepth tOnlySet C2 ≤ 1 := by
      refine gateDepth_flatten_disjoint tOnlySet _ ?_ ?_
      · rw [List.pairwise_map]
        refine hnd.imp fun {a b} hab g₁ hg₁ g₂ hg₂ i₁ i₂ ↦ ?_
        have hne : a.succ ≠ b.succ := fun h ↦ hab (Fin.succ_injective _ h)
        rw [circuitTdg_wires_eq a.succ hg₁ i₁, circuitTdg_wires_eq b.succ hg₂ i₂]
        exact hne
      · intro C hC
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hC
        exact circuitTdg_tDepth_le j.succ
    have hd4 : gateDepth tOnlySet C4 ≤ 1 := by
      refine gateDepth_of_disjoint_wires tOnlySet C4 ?_
      have hpwT : (L.map fun j ↦ placedT j.succ).Pairwise
          fun g₁ g₂ ↦ ∀ i₁ i₂, g₁.wires i₁ ≠ g₂.wires i₂ := by
        rw [List.pairwise_map]
        exact hnd.imp fun {a b} hab i₁ i₂ ↦ by
          change wire1 a.succ i₁ ≠ wire1 b.succ i₂
          rw [Fin.eq_zero i₁, Fin.eq_zero i₂, wire1_apply, wire1_apply]
          exact fun h ↦ hab (Fin.succ_injective _ h)
      dsimp only [C4]
      split_ifs
      · simp only [List.singleton_append, List.pairwise_cons]
        refine ⟨fun g hg i₁ i₂ ↦ ?_, hpwT⟩
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hg
        change wire1 (0 : Fin (n + 1)) i₁ ≠ wire1 j.succ i₂
        rw [Fin.eq_zero i₁, Fin.eq_zero i₂, wire1_apply, wire1_apply]
        exact (Fin.succ_ne_zero j).symm
      · simpa using hpwT
    have hd5 : gateDepth tOnlySet C5 = 0 :=
      gateDepth_eq_zero_of_disjoint hC5_over disjoint_clifford_tOnly
    have a1 := gateDepth_append_le tOnlySet (C1 ++ C2 ++ C3 ++ C4) C5
    have a2 := gateDepth_append_le tOnlySet (C1 ++ C2 ++ C3) C4
    have a3 := gateDepth_append_le tOnlySet (C1 ++ C2) C3
    have a4 := gateDepth_append_le tOnlySet C1 C2
    change gateDepth tOnlySet W ≤ 2
    dsimp only [W]; omega
  · -- Count `= m + (m + m % 2) = 2 * S.card + S.card % 2`.
    have hc1 : gateCount tOnlySet C1 = 0 :=
      gateCount_eq_zero_of_disjoint hC1_over disjoint_clifford_tOnly
    have hc3 : gateCount tOnlySet C3 = 0 := hc1
    have hc2 : gateCount tOnlySet C2 = m := by
      have haux : ∀ l : List (Fin n),
          gateCount tOnlySet ((l.map fun j ↦ circuitTdg j.succ).flatten) = l.length := by
        intro l; induction l with
        | nil => simp
        | cons a l ih =>
          rw [List.map_cons, List.flatten_cons, gateCount_append, ih, List.length_cons]
          have h1 : gateCount tOnlySet (circuitTdg a.succ) = 1 := circuitTdg_tCount a.succ
          omega
      exact haux L
    have hc4 : gateCount tOnlySet C4 = m + m % 2 := by
      classical
      have hmapT : ∀ l : List (Fin n),
          gateCount tOnlySet (l.map fun j ↦ placedT j.succ) = l.length := by
        intro l; induction l with
        | nil => simp
        | cons a l ih =>
          rw [List.map_cons, gateCount_cons, ih]
          simp only [placedT_mem_tOnly, ↓reduceIte, List.length_cons, Nat.add_comm]
      dsimp only [C4]
      rw [gateCount_append, hmapT L]
      rcases Nat.mod_two_eq_zero_or_one m with hm0 | hm1
      · simp [hm0, m]
      · simp only [hm1, ↓reduceIte, gateCount_cons, gateCount_nil, placedT_mem_tOnly, add_zero]
        omega
    have hc5 : gateCount tOnlySet C5 = 0 :=
      gateCount_eq_zero_of_disjoint hC5_over disjoint_clifford_tOnly
    change gateCount tOnlySet W ≤ 2 * S.card + S.card % 2
    dsimp only [W]
    simp only [gateCount_append, hc1, hc2, hc3, hc4, hc5, m, hlen]
    omega

/-- **Lemma 5 (`thm:ctrlsdepth`)**: `c(S^{\otimes k})` can be implemented in constant `T`-depth
(`≤ 2`, hence `≤ 54`) and `O(k)` `T`-count (`≤ 2k + 1`, hence `≤ 42k`) without ancillas (for all
`k`, in particular `k ≥ 3`). -/
theorem controlled_phaseS_layer_depth (k : ℕ) :
    ∃ W : Circuit (k + 1),
      Circuit.IsOver cliffordTGateSet W ∧
      Circuit.matrix W = controlledUnitary (Circuit.matrix ((List.finRange k).map placedS)) ∧
      tDepth W ≤ 54 ∧
      tCount W ≤ 42 * k := by
  obtain ⟨W, hW_over, hW_mat, hW_dep, hW_cnt⟩ :=
    controlled_phaseS_subset (Finset.univ : Finset (Fin k))
  have hperm : ∀ (L₁ L₂ : List (Fin k)), L₁.Perm L₂ →
      Circuit.matrix (L₁.map placedS) = Circuit.matrix (L₂.map placedS) := by
    intro L₁ L₂ hp
    induction hp with
    | nil => rfl
    | cons a _ ih => simp [ih]
    | swap a b l =>
      simp only [List.map_cons, Circuit.matrix_cons, mul_assoc]
      congr 1
      by_cases hab : a = b
      · subst hab; rfl
      · exact PlacedGate.commute_of_disjoint (fun _ _ ↦ hab)
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  have heq_mat : Circuit.matrix ((Finset.univ : Finset (Fin k)).toList.map placedS) =
      Circuit.matrix ((List.finRange k).map placedS) := by
    apply hperm
    exact (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (List.nodup_finRange k)).mpr
      fun j ↦ by simp
  rw [heq_mat] at hW_mat
  have hcard : (Finset.univ : Finset (Fin k)).card = k := by simp
  rw [hcard] at hW_cnt
  refine ⟨W, hW_over, hW_mat, by omega, ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp at hW_cnt; omega
  · have : k % 2 ≤ 1 := Nat.lt_succ_iff.mp (Nat.mod_lt k (by omega))
    omega

/-- **Lemma 5 (`thm:ctrlsdepth`, two-borrowed-ancilla branch)**: `c(S^{\otimes k})` can be
implemented with two borrowed ancillas in constant `T`-depth (`≤ 54`) and `O(k)` `T`-count
(`≤ 42 * k`) for every `k : ℕ`. -/
theorem controlled_phaseS_layer_borrowed (k : ℕ) :
    ∃ W : Circuit ((k + 1) + 2),
      Circuit.IsOver cliffordTGateSet W ∧
      ImplementsWithBorrowedAncillas W.matrix
        (controlledUnitary (Circuit.matrix ((List.finRange k).map placedS))) ∧
      tDepth W ≤ 54 ∧
      tCount W ≤ 42 * k := by
  obtain ⟨W₀, hW₀_over, hW₀_mat, hW₀_dep, hW₀_cnt⟩ := controlled_phaseS_layer_depth k
  refine ⟨W₀.mapWires (mainEmb (k + 1) 2), isOver_mapWires _ hW₀_over, ?_, ?_, ?_⟩
  · rw [circuit_matrix_mapWires_eq_place, hW₀_mat]; rfl
  · rw [tDepth_mapWires]; exact hW₀_dep
  · rw [tCount_mapWires]; exact hW₀_cnt

/-! ### Controlled disjoint `CZ` layer (`c(∏ CZ_{a_j, b_j})`) in `T`-depth `≤ 12`,
  `T`-count `≤ 14 m` -/

private lemma czGate_mul_self : czGate * czGate = 1 := by
  apply Subtype.ext; ext y x
  rw [Submonoid.coe_mul, OneMemClass.coe_one, Matrix.mul_apply, Matrix.one_apply,
    Finset.sum_eq_single x]
  · by_cases hyx : y = x
    · subst hyx; simp only [czGate_apply, ↓reduceIte]; cases y 0 <;> cases y 1 <;> simp
    · simp [czGate_apply, hyx]
  · intro z _ hz; simp only [czGate_apply, hz, ↓reduceIte, mul_zero]
  · intro h; exact absurd (Finset.mem_univ x) h

private lemma cczGate_eq_controlled_cz : cczGate = controlledUnitary czGate := by
  apply Subtype.ext; ext y x
  rw [cczGate_apply, controlledUnitary_apply, czGate_apply]
  have hyx_iff : y = x ↔ (y 0 = x 0 ∧ y ∘ Fin.succ = x ∘ Fin.succ) := by
    constructor
    · intro h; subst h; exact ⟨rfl, rfl⟩
    · rintro ⟨h0, hs⟩; funext i; exact Fin.cases h0 (fun j ↦ congrFun hs j) i
  by_cases hyx : y = x
  · subst hyx; cases y 0 <;> simp [Function.comp_apply]
  · rw [ite_eq_right hyx]
    by_cases h0 : y 0 = x 0
    · have hs : y ∘ Fin.succ ≠ x ∘ Fin.succ := fun hs ↦ hyx (hyx_iff.mpr ⟨h0, hs⟩)
      rw [ite_eq_left h0]; cases x 0 <;> simp [hs]
    · rw [ite_eq_right h0]

/-- Any product of pairwise wire-disjoint `CZ` gates on `Fin n` can be controlled over
`cliffordTGateSet` without ancillas with `T`-depth `≤ 12` and `T`-count `≤ 14 * pairs.length`
via Lemma 3 toggle detection + Amy et al.'s `CCZ` circuit. -/
theorem controlled_cz_pairs_depth {n : ℕ} (pairs : List (Fin n × Fin n))
    (hne : ∀ p ∈ pairs, p.1 ≠ p.2)
    (hpw : pairs.Pairwise fun p q ↦ p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) :
    ∃ W : Circuit (n + 1),
      Circuit.IsOver cliffordTGateSet W ∧
      Circuit.matrix W = controlledUnitary
        ((pairs.attach.map fun ⟨p, hp⟩ ↦ place (wire2 p.1 p.2 (hne p hp)) czGate).prod) ∧
      tDepth W ≤ 12 ∧
      tCount W ≤ 14 * pairs.length := by
  let cV : Circuit 3 := circuitCCZ (0 : Fin 3) 1 2 (by decide) (by decide) (by decide)
  have hcV_over : Circuit.IsOver cliffordTGateSet cV := circuitCCZ_isOver _ _ _ _ _ _
  have hcV_mat : Circuit.matrix cV = controlledUnitary czGate := by
    rw [← cczGate_eq_controlled_cz]; exact ccz_threeQubit
  have hcV_dep : gateDepth tOnlySet cV ≤ 3 := circuitCCZ_tDepth_le _ _ _ _ _ _
  have hcV_cnt : gateCount tOnlySet cV = 7 := circuitCCZ_tCount _ _ _ _ _ _
  let ts : List (Fin 2 ↪ Fin (n + 1)) :=
    pairs.attach.map fun ⟨p, hp⟩ ↦ (wire2 p.1 p.2 (hne p hp)).trans (targetEmb n)
  have hc : ∀ t ∈ ts, ∀ i, t i ≠ (0 : Fin (n + 1)) := by
    intro t ht i; obtain ⟨⟨p, hp⟩, _, rfl⟩ := List.mem_map.mp ht; exact Fin.succ_ne_zero _
  have hpw_ts : ts.Pairwise fun t₁ t₂ ↦ ∀ i j, t₁ i ≠ t₂ j := by
    unfold ts; rw [List.pairwise_map]
    have hpw_att : pairs.attach.Pairwise fun a b ↦
        a.1.1 ≠ b.1.1 ∧ a.1.1 ≠ b.1.2 ∧ a.1.2 ≠ b.1.1 ∧ a.1.2 ≠ b.1.2 := by
      have hmap : pairs.attach.map Subtype.val = pairs := by
        simpa using (List.attach_map_val (l := pairs) (f := id))
      rw [← hmap, List.pairwise_map] at hpw
      exact hpw
    refine hpw_att.imp ?_
    rintro ⟨p, _⟩ ⟨q, _⟩ ⟨h11, h12, h21, h22⟩ i j h
    have h' := Fin.succ_injective _ h
    fin_cases i <;> fin_cases j <;> simp_all [wire2_zero, wire2_one]
  have hdisjG : Disjoint cnotGateSet tOnlySet :=
    Disjoint.mono_left cnotGateSet_subset_clifford disjoint_clifford_tOnly
  obtain ⟨W, hW_over, hW_mat, hW_dep, hW_cnt, _⟩ :=
    toggle_hermitian_list_no_ancilla (by omega : 1 ≤ 2) czGate czGate_mul_self
      (cnotGateSet_subset_clifford.trans cliffordGateSet_subset_cliffordT) hdisjG
      cV hcV_over hcV_mat (0 : Fin (n + 1)) ts hc hpw_ts
  refine ⟨W, hW_over, ?_, ?_, ?_⟩
  · rw [hW_mat]
    let ts₀ : List (Fin 2 ↪ Fin n) := pairs.attach.map fun ⟨p, hp⟩ ↦ wire2 p.1 p.2 (hne p hp)
    have hts_eq : ts = ts₀.map (·.trans (targetEmb n)) := by
      simp [ts, ts₀, List.map_map, Function.comp_def]
    have haux : ∀ (l : List (Fin 2 ↪ Fin n)),
        (l.map fun t₀ ↦ place (consEmb (0 : Fin (n + 1)) (t₀.trans (targetEmb n))
          (fun _ ↦ Fin.succ_ne_zero _)) (controlledUnitary czGate)).prod =
        controlledUnitary ((l.map fun t₀ ↦ place t₀ czGate).prod) := by
      intro l; induction l with
      | nil => simp [controlledUnitary_one]
      | cons t₀ l ih =>
        rw [List.map_cons, List.prod_cons, place_consEmb_controlledUnitary, ih,
          List.map_cons, List.prod_cons, controlledUnitary_mul]
    have hlist_eq : (ts.attach.map fun ⟨t, ht⟩ ↦
        place (consEmb (0 : Fin (n + 1)) t (hc t ht)) (controlledUnitary czGate)) =
        ts₀.map fun t₀ ↦ place (consEmb (0 : Fin (n + 1)) (t₀.trans (targetEmb n))
          (fun _ ↦ Fin.succ_ne_zero _)) (controlledUnitary czGate) := by
      refine List.ext_getElem (by simp [hts_eq]) fun i hi₁ hi₂ ↦ ?_
      simp only [List.getElem_map, List.getElem_attach]
      refine congrArg (fun e ↦ place e (controlledUnitary czGate)) ?_
      ext j
      have hti : ts[i]'(by simpa using hi₁) =
          (ts₀[i]'(by simpa using hi₂)).trans (targetEmb n) := by
        simp [hts_eq]
      cases j using Fin.cases with
      | zero => rfl
      | succ k =>
        apply congrArg Fin.val
        change (ts[i]'(by simpa using hi₁)) k =
          ((ts₀[i]'(by simpa using hi₂)).trans (targetEmb n)) k
        rw [hti]
    have hrhs : (ts₀.map fun t ↦ place t czGate) =
        pairs.attach.map fun ⟨p, hp⟩ ↦ place (wire2 p.1 p.2 (hne p hp)) czGate := by
      simp [ts₀, List.map_map, Function.comp_def]
    rw [hlist_eq, haux ts₀, hrhs]
  · change gateDepth tOnlySet W ≤ 12; omega
  · change gateCount tOnlySet W ≤ 14 * pairs.length
    have hlen : ts.length = pairs.length := by simp [ts]
    rw [hcV_cnt, hlen] at hW_cnt; omega

end Papers.arxiv_2512_24982
