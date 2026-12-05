module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kassie Archer, Aaron Geary, Robert P.
   Laudone, "Seaweed algebras with restricted part sizes", arXiv:2512.05890v3,
   https://arxiv.org/abs/2512.05890. Original paper copyright (c) 2026 Kassie Archer, Aaron Geary,
   Robert P. Laudone, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5
   of CC BY 4.0). Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_05890.GeneratingFunctions
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Linarith

/-!
# Odd-Part Count and Path/Endpoint Formula

This module formalizes the odd-part count `oddPartsCount`, the fixed-endpoint multiplicity
`Meander.fixedInc`, and the path/endpoint counting identity
`2 * M.pathCount = oddPartsCount M.upper + oddPartsCount M.lower` (with acyclic specialization
`2 * M.meanderIndex = oddPartsCount M.upper + oddPartsCount M.lower`) from Kassie Archer, Aaron
Geary, and Robert P. Laudone, *Seaweed algebras with restricted part sizes* (`arXiv:2512.05890v3`)
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2512_05890.oddPartsCount`,
  `Papers.arxiv_2512_05890.card_filter_compArcPerm_eq_self`: odd part count of a composition and
  equality with fixed points of `compArcPerm`.
- `Papers.arxiv_2512_05890.Meander.fixedInc`,
  `Papers.arxiv_2512_05890.Meander.sum_fixedInc_of_isPathComponent`: fixed-arc endpoint
  multiplicity at each node and proof that every path component sums to `2`.
- `Papers.arxiv_2512_05890.two_mul_pathCount_eq_fixedCount`,
  `Papers.arxiv_2512_05890.two_mul_pathCount_eq_oddPartsCount`,
  `Papers.arxiv_2512_05890.two_mul_meanderIndex_of_isAcyclic`: path-count and acyclic-index
  formulas in terms of odd part counts.

## Source correspondence

- Section 3 (`lines 754–758`) and Section 6 (`line 1562`): `oddPartsCount`,
  `two_mul_pathCount_eq_oddPartsCount`, `two_mul_meanderIndex_of_isAcyclic`.
-/

public section

namespace Papers.arxiv_2512_05890

/-! ### Odd-part count of a composition -/

/-- Number of odd part sizes in a composition `c : Composition n`. -/
@[expose] def oddPartsCount {n : ℕ} (c : Composition n) : ℕ :=
  c.blocks.countP (fun b ↦ b % 2 == 1)

theorem oddPartsCount_def {n : ℕ} (c : Composition n) :
    oddPartsCount c = c.blocks.countP (fun b ↦ b % 2 == 1) :=
  rfl

@[simp]
theorem oddPartsCount_zero (c : Composition 0) : oddPartsCount c = 0 := by
  rw [oddPartsCount_def, (Composition.blocks_eq_nil c).mpr rfl]; rfl

@[simp]
theorem oddPartsCount_ones (n : ℕ) : oddPartsCount (Composition.ones n) = n := by
  simp [oddPartsCount, Composition.ones_blocks, List.countP_replicate]

@[simp]
theorem oddPartsCount_single {n : ℕ} (hn : 0 < n) :
    oddPartsCount (Composition.single n hn) = n % 2 := by
  simp only [oddPartsCount, Composition.single_blocks, List.countP_cons, List.countP_nil,
    zero_add]
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]

@[simp]
theorem oddPartsCount_append {m n : ℕ} (c₁ : Composition m) (c₂ : Composition n) :
    oddPartsCount (c₁.append c₂) = oddPartsCount c₁ + oddPartsCount c₂ := by
  simp [oddPartsCount, Composition.append, List.countP_append]

@[simp]
theorem oddPartsCount_cast {m n : ℕ} (c : Composition m) (hmn : m = n) :
    oddPartsCount (c.cast hmn) = oddPartsCount c := by
  subst hmn; rfl

private lemma card_filter_listArcVal_eq_self :
    ∀ L : List ℕ,
      ((Finset.range L.sum).filter fun k ↦ listArcVal L k = k).card =
        L.countP (fun b ↦ b % 2 == 1)
  | [] => by simp
  | b :: bs => by
    rw [List.sum_cons, List.countP_cons]
    have hsplit : Finset.range (b + bs.sum) = Finset.range b ∪ Finset.Ico b (b + bs.sum) := by
      ext k; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
    have hdisj : Disjoint ((Finset.range b).filter fun k ↦ listArcVal (b :: bs) k = k)
        ((Finset.Ico b (b + bs.sum)).filter fun k ↦ listArcVal (b :: bs) k = k) := by
      rw [Finset.disjoint_left]; intro k h1 h2
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
    have hhead : ((Finset.range b).filter fun k ↦ listArcVal (b :: bs) k = k).card =
        if (b % 2 == 1) = true then 1 else 0 := by
      rcases Nat.mod_two_eq_zero_or_one b with hb | hb
      · have hemp : ((Finset.range b).filter fun k ↦ listArcVal (b :: bs) k = k) = ∅ :=
          Finset.filter_eq_empty_iff.mpr fun k hk ↦ by
            rw [Finset.mem_range] at hk; rw [listArcVal_cons, ite_eq_left_iff.mpr (by omega)]; omega
        rw [hemp]; simp [hb]
      · have hsing : ((Finset.range b).filter fun k ↦ listArcVal (b :: bs) k = k) = {b / 2} := by
          ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
          refine ⟨fun ⟨hk, hv⟩ ↦ by
            rw [listArcVal_cons, ite_eq_left_iff.mpr (by omega)] at hv; omega, fun h ↦ ?_⟩
          subst h; exact ⟨by omega, by rw [listArcVal_cons, ite_eq_left_iff.mpr (by omega)]; omega⟩
        rw [hsing]; simp [hb]
    have htail : ((Finset.Ico b (b + bs.sum)).filter fun k ↦ listArcVal (b :: bs) k = k).card =
        ((Finset.range bs.sum).filter fun k ↦ listArcVal bs k = k).card := by
      refine Finset.card_bij (fun k _ ↦ k - b) (fun k hk ↦ ?_) (fun _ h1 _ h2 heq ↦ ?_)
        (fun k' hk' ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range] at hk ⊢
        rw [listArcVal_cons, ite_eq_right_iff.mpr (by omega)] at hk; omega
      · simp only [Finset.mem_filter, Finset.mem_Ico] at h1 h2; omega
      · simp only [Finset.mem_filter, Finset.mem_range] at hk'
        refine ⟨b + k', Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩,
          by omega⟩
        rw [listArcVal_cons, ite_eq_right_iff.mpr (by omega), Nat.add_sub_cancel_left]; omega
    rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint hdisj, hhead, htail,
      card_filter_listArcVal_eq_self bs]
    omega

/-- The number of fixed points of `compArcPerm c` equals `oddPartsCount c`. -/
theorem card_filter_compArcPerm_eq_self {n : ℕ} (c : Composition n) :
    (Finset.univ.filter fun v : Fin n ↦ compArcPerm c v = v).card = oddPartsCount c := by
  rw [oddPartsCount_def, ← card_filter_listArcVal_eq_self c.blocks]
  refine Finset.card_bij (fun v _ ↦ v.val) (fun v hv ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h)
    (fun k hk ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff, coe_compArcPerm_apply]
      at hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by simp [c.blocks_sum]), hv⟩
  · simp only [Finset.mem_filter, Finset.mem_range] at hk
    exact ⟨⟨k, by simpa [c.blocks_sum] using hk.1⟩,
      by simpa [Fin.ext_iff, coe_compArcPerm_apply] using hk.2, rfl⟩

/-! ### Path/endpoint counting formula -/

/-- Number of fixed-arc incidences (`upperArc v = v` and `lowerArc v = v`) at node `v` of `M`. -/
@[expose] def Meander.fixedInc {n : ℕ} (M : Meander n) (v : Fin n) : ℕ :=
  (if M.upperArc v = v then 1 else 0) + (if M.lowerArc v = v then 1 else 0)

theorem Meander.fixedInc_def {n : ℕ} (M : Meander n) (v : Fin n) :
    M.fixedInc v = (if M.upperArc v = v then 1 else 0) + (if M.lowerArc v = v then 1 else 0) :=
  rfl

@[simp]
theorem Meander.fixedInc_swap {n : ℕ} (M : Meander n) (v : Fin n) :
    M.swap.fixedInc v = M.fixedInc v := by
  rw [Meander.fixedInc_def, Meander.fixedInc_def, M.swap_upperArc, M.swap_lowerArc, add_comm]

private lemma mk_eq_of_mem {V : Type*} {G : SimpleGraph V} {u : V}
    {C : G.ConnectedComponent} (h : u ∈ C.supp) : G.connectedComponentMk u = C := by
  simpa [SimpleGraph.ConnectedComponent.mem_supp_iff] using h

private def altWalk {n : ℕ} (M : Meander n) (v₀ : Fin n) : ℕ → Fin n
  | 0 => v₀
  | k + 1 => if k % 2 = 0 then M.lowerArc (altWalk M v₀ k) else M.upperArc (altWalk M v₀ k)

private lemma altWalk_mem_supp {n : ℕ} (M : Meander n) {v₀ : Fin n}
    {C : M.meanderGraph.ConnectedComponent} (hv₀ : v₀ ∈ C.supp) :
    ∀ k : ℕ, altWalk M v₀ k ∈ C.supp
  | 0 => hv₀
  | k + 1 => by
    have ih := altWalk_mem_supp M hv₀ k
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at ih ⊢
    rw [← ih, SimpleGraph.ConnectedComponent.eq]; dsimp [altWalk]
    split_ifs <;> [exact (M.reachable_lowerArc _).symm; exact (M.reachable_upperArc _).symm]

private lemma sum_fixedInc_of_exists_upperFix {n : ℕ} (M : Meander n)
    {C : M.meanderGraph.ConnectedComponent}
    [DecidablePred fun v : Fin n ↦ M.meanderGraph.connectedComponentMk v = C]
    {v₀ : Fin n} (hv₀ : v₀ ∈ C.supp) (hfix : M.upperArc v₀ = v₀) :
    (Finset.univ.filter fun v : Fin n ↦
        M.meanderGraph.connectedComponentMk v = C).sum M.fixedInc = 2 := by
  classical
  let a := altWalk M v₀
  let step : ℕ → Fin n → Fin n := fun k x ↦ if k % 2 = 0 then M.lowerArc x else M.upperArc x
  have ha_succ : ∀ k, a (k + 1) = step k (a k) := fun _ ↦ rfl
  have hstep_inv : ∀ k x, step k (step k x) = x := fun k x ↦ by dsimp [step]; split_ifs <;> simp
  have hstep_par : ∀ {x y : ℕ}, x % 2 = y % 2 → step x = step y := fun h ↦ by simp [step, h]
  have hcol : ∃ k : ℕ, ∃ i < k, a i = a k := by
    obtain ⟨i, j, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun i : Fin (n + 1) ↦ a i.val) (by simp)
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
    · exact ⟨j.val, i.val, h, heq⟩
    · exact ⟨i.val, j.val, h, heq.symm⟩
  let j₀ := Nat.find hcol
  have hj₀_spec : ∃ i < j₀, a i = a j₀ := Nat.find_spec hcol
  have hj₀_pos : 1 ≤ j₀ := by rcases hj₀_spec with ⟨i, hi, _⟩; omega
  let m := j₀ - 1
  have hm_eq : m + 1 = j₀ := Nat.sub_add_cancel hj₀_pos
  have hmin : ∀ {x y : ℕ}, x < y → y ≤ m → a x ≠ a y := fun hxy hym heq ↦
    Nat.find_min hcol (by omega) ⟨_, hxy, heq⟩
  have hfold : a (m + 1) = a m := by
    rw [← hm_eq] at hj₀_spec; rcases hj₀_spec with ⟨i, hi, heq⟩; by_contra hne
    have him : i < m := by rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with h | rfl <;> tauto
    by_cases hpar : i % 2 = m % 2
    · exact hmin (show i + 1 < m by omega) le_rfl
        (by rw [ha_succ, hstep_par hpar, heq, ha_succ, hstep_inv])
    · by_cases hi0 : i = 0
      · subst hi0; have hm_odd : m % 2 ≠ 0 := by omega
        exact hmin (show 0 < m by omega) le_rfl (calc
          a 0 = M.upperArc v₀ := hfix.symm
          _ = M.upperArc (a (m + 1)) := congrArg M.upperArc heq
          _ = M.upperArc (step m (a m)) := rfl
          _ = a m := by simp [step, hm_odd])
      · have hpar' : (i - 1) % 2 = m % 2 := by omega
        have ha_i : a i = step (i - 1) (a (i - 1)) := by
          conv_lhs => rw [show i = i - 1 + 1 by omega]
          rfl
        have hst := congr_arg (step m) (ha_i.symm.trans (heq.trans (ha_succ m)))
        rw [← hstep_par hpar', hstep_inv, hstep_par hpar', hstep_inv] at hst
        exact hmin (show i - 1 < m by omega) le_rfl hst
  have hstep_fwd : ∀ k, step k (a k) = if k = m then a m else a (k + 1) := fun k ↦ by
    split_ifs with hkm <;> [exact hkm ▸ (ha_succ m).symm.trans hfold; exact (ha_succ k).symm]
  have hstep_bwd : ∀ {k : ℕ}, 1 ≤ k → step (k - 1) (a k) = a (k - 1) := fun {k} hk ↦ by
    conv_lhs => rw [show k = k - 1 + 1 by omega, ha_succ]; exact hstep_inv (k - 1) (a (k - 1))
  have harc_mem : ∀ {k : ℕ}, k ≤ m → ∀ w, (w = M.upperArc (a k) ∨ w = M.lowerArc (a k)) →
      ∃ k' ≤ m, a k' = w := fun {k} hk w hw ↦ by
    by_cases hk0 : k = 0
    · subst hk0; rcases hw with rfl | rfl
      · exact ⟨0, by omega, hfix.symm⟩
      · change ∃ k' ≤ m, a k' = step 0 (a 0); rw [hstep_fwd 0]; by_cases hm0 : 0 = m
        · simp only [hm0, ↓reduceIte]; exact ⟨m, le_rfl, rfl⟩
        · simp only [hm0, ↓reduceIte]; exact ⟨1, by omega, rfl⟩
    · have hcases : w = step k (a k) ∨ w = step (k - 1) (a k) := by
        dsimp [step]; by_cases hpar : k % 2 = 0
        · simp only [hpar, ↓reduceIte, show (k - 1) % 2 ≠ 0 by omega]; exact hw.symm
        · simp only [hpar, ↓reduceIte, show (k - 1) % 2 = 0 by omega]; exact hw
      rcases hcases with rfl | rfl
      · rw [hstep_fwd k]; by_cases hkm : k = m
        · simp only [hkm, ↓reduceIte]; exact ⟨m, le_rfl, rfl⟩
        · simp only [hkm, ↓reduceIte]; exact ⟨k + 1, by omega, rfl⟩
      · exact ⟨k - 1, by omega, (hstep_bwd (by omega)).symm⟩
  let S := (Finset.range (m + 1)).image a
  have hS_eq : (Finset.univ.filter fun v : Fin n ↦
      M.meanderGraph.connectedComponentMk v = C) = S := by
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, S, Finset.mem_image,
      Finset.mem_range]
    refine ⟨fun hv ↦ ?_, fun ⟨k, _, hk⟩ ↦ hk ▸ by
      simpa [SimpleGraph.ConnectedComponent.mem_supp_iff] using altWalk_mem_supp M hv₀ k⟩
    have hr : M.meanderGraph.Reachable v₀ v := by
      rw [← SimpleGraph.ConnectedComponent.eq, mk_eq_of_mem hv₀, hv]
    rw [SimpleGraph.reachable_iff_reflTransGen] at hr
    suffices ∀ w, Relation.ReflTransGen M.meanderGraph.Adj v₀ w → ∃ k < m + 1, a k = w from
      this v hr
    intro w hrw; induction hrw with
    | refl => exact ⟨0, by omega, rfl⟩
    | @tail b c _ hadj ih =>
      rcases ih with ⟨k, hk, rfl⟩
      rcases harc_mem (Nat.lt_succ_iff.mp hk) c
          (Or.imp Eq.symm Eq.symm ((M.meanderGraph_adj _ _).mp hadj).2) with ⟨k', hk', hk'c⟩
      exact ⟨k', by omega, hk'c⟩
  rw [hS_eq, Finset.sum_image (fun x hx y hy heq ↦ by
    simp only [Finset.mem_coe, Finset.mem_range] at hx hy
    rcases lt_trichotomy x y with h | rfl | h
    · exact absurd heq (hmin h (by omega))
    · rfl
    · exact absurd heq.symm (hmin h (by omega)))]
  have fixedInc_step_eq : ∀ k : ℕ, M.fixedInc (a k) =
      (if step k (a k) = a k then 1 else 0) +
      (if (if k % 2 = 0 then M.upperArc (a k) else M.lowerArc (a k)) = a k then 1 else 0) :=
    fun k ↦ by
      dsimp [Meander.fixedInc, step]; by_cases h : k % 2 = 0 <;> simp [h, add_comm]
  have hprev_eq : ∀ {k : ℕ}, 1 ≤ k →
      (if k % 2 = 0 then M.upperArc (a k) else M.lowerArc (a k)) = step (k - 1) (a k) :=
    fun {k} hk ↦ by
      dsimp [step]; by_cases h : k % 2 = 0 <;> simp [h, show (k - 1) % 2 = 0 ↔ k % 2 ≠ 0 by omega]
  rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
  · have hl0 : M.lowerArc v₀ = v₀ := by
      have h0 := hstep_fwd 0; simp only [step, Nat.zero_mod, ↓reduceIte, a, altWalk, hm0] at h0
      exact h0
    rw [hm0, zero_add, Finset.sum_range_one]
    simp [Meander.fixedInc_def, a, altWalk, hfix, hl0]
  · have hzero : M.fixedInc (a 0) = 1 := by
      have hl0 : M.lowerArc v₀ ≠ v₀ := by
        change step 0 (a 0) ≠ a 0; rw [hstep_fwd 0, ite_eq_right_iff.mpr (by omega)]
        exact (hmin (show 0 < 1 by omega) (by omega)).symm
      simp [Meander.fixedInc_def, a, altWalk, hfix, hl0]
    have hlast : M.fixedInc (a m) = 1 := by
      rw [fixedInc_step_eq m]; simp only [hstep_fwd m, ↓reduceIte, hprev_eq (show 1 ≤ m by omega),
        hstep_bwd (show 1 ≤ m by omega), hmin (show m - 1 < m by omega) le_rfl]
    have hmid : (Finset.range (m - 1)).sum (fun k ↦ M.fixedInc (a (k + 1))) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_; simp only [Finset.mem_range] at hk
      have h1 : step (k + 1) (a (k + 1)) ≠ a (k + 1) := by
        rw [hstep_fwd (k + 1), ite_eq_right_iff.mpr (by omega)]
        exact (hmin (show k + 1 < k + 2 by omega) (by omega)).symm
      have h2 : (if (k + 1) % 2 = 0 then M.upperArc (a (k + 1)) else M.lowerArc (a (k + 1))) ≠
          a (k + 1) := by
        rw [hprev_eq (show 1 ≤ k + 1 by omega), hstep_bwd (show 1 ≤ k + 1 by omega),
          Nat.add_sub_cancel]
        exact hmin (show k < k + 1 by omega) (by omega)
      rw [fixedInc_step_eq (k + 1)]; simp [h1, h2]
    rw [Finset.sum_range_succ, hlast, ← show m - 1 + 1 = m by omega, Finset.sum_range_succ',
      hmid, hzero]

/-- In any path component `C` of `M`, the sum of `M.fixedInc` over `C` equals `2`. -/
theorem Meander.sum_fixedInc_of_isPathComponent {n : ℕ} (M : Meander n)
    {C : M.meanderGraph.ConnectedComponent}
    [DecidablePred fun v : Fin n ↦ M.meanderGraph.connectedComponentMk v = C]
    (hC : M.IsPathComponent C) :
    (Finset.univ.filter fun v : Fin n ↦
        M.meanderGraph.connectedComponentMk v = C).sum M.fixedInc = 2 := by
  classical
  rcases (M.isPathComponent_def C).mp hC with ⟨v₀, hv₀, hu | hl⟩
  · exact sum_fixedInc_of_exists_upperFix M hv₀ hu
  · let C' := M.swap.meanderGraph.connectedComponentMk v₀
    have hsum' := sum_fixedInc_of_exists_upperFix M.swap (C := C') (v₀ := v₀)
      (by simp [C']) (by simpa using hl)
    have hfilt : (Finset.univ.filter fun v : Fin n ↦ M.meanderGraph.connectedComponentMk v = C) =
        Finset.univ.filter fun v : Fin n ↦ M.swap.meanderGraph.connectedComponentMk v = C' := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, C',
        SimpleGraph.ConnectedComponent.eq]
      rw [← mk_eq_of_mem hv₀, SimpleGraph.ConnectedComponent.eq,
        ← M.swap.reachBool_eq_true_iff, M.reachBool_swap, M.reachBool_eq_true_iff]
    rw [hfilt]; simp_rw [← M.fixedInc_swap]; exact hsum'

/-- Every path component `C` contains two fixed-point incidences, so `2 * M.pathCount` equals the
total number of vertices fixed by `M.upperArc` or `M.lowerArc`. -/
theorem two_mul_pathCount_eq_fixedCount {n : ℕ} (M : Meander n) :
    2 * M.pathCount =
      (Finset.univ.filter fun v : Fin n ↦ M.upperArc v = v).card +
        (Finset.univ.filter fun v : Fin n ↦ M.lowerArc v = v).card := by
  classical
  have hsum_fixed :
      (Finset.univ.filter fun v : Fin n ↦ M.upperArc v = v).card +
        (Finset.univ.filter fun v : Fin n ↦ M.lowerArc v = v).card =
      (Finset.univ : Finset (Fin n)).sum M.fixedInc := by
    rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]; rfl
  rw [hsum_fixed, ← Finset.sum_fiberwise (Finset.univ : Finset (Fin n))
    M.meanderGraph.connectedComponentMk M.fixedInc]
  have hcomp_sum : ∀ C : M.meanderGraph.ConnectedComponent,
      (Finset.univ.filter fun v : Fin n ↦ M.meanderGraph.connectedComponentMk v = C).sum
        M.fixedInc = if M.IsPathComponent C then 2 else 0 := fun C ↦ by
    split_ifs with hC
    · exact M.sum_fixedInc_of_isPathComponent hC
    · refine Finset.sum_eq_zero fun v hv ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      have hcyc : M.IsCycleComponent C := by
        by_contra hn; exact hC ((M.isPathComponent_iff_not_isCycleComponent C).mpr hn)
      have hne := (M.isCycleComponent_def C).mp hcyc v
        (by rwa [SimpleGraph.ConnectedComponent.mem_supp_iff])
      simp [Meander.fixedInc_def, hne.1, hne.2]
  simp_rw [hcomp_sum]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
    ← M.pathCount_def, mul_comm _ 2]

/-- For any meander `M`, `2 * M.pathCount = oddPartsCount M.upper + oddPartsCount M.lower`. -/
theorem two_mul_pathCount_eq_oddPartsCount {n : ℕ} (M : Meander n) :
    2 * M.pathCount = oddPartsCount M.upper + oddPartsCount M.lower := by
  rw [two_mul_pathCount_eq_fixedCount, Meander.upperArc_def, Meander.lowerArc_def,
    card_filter_compArcPerm_eq_self, card_filter_compArcPerm_eq_self]

/-- For an acyclic meander `M`,
`2 * M.meanderIndex = oddPartsCount M.upper + oddPartsCount M.lower`. -/
theorem two_mul_meanderIndex_of_isAcyclic {n : ℕ} {M : Meander n} (hM : M.IsAcyclic) :
    2 * M.meanderIndex = oddPartsCount M.upper + oddPartsCount M.lower := by
  rw [M.meanderIndex_of_isAcyclic hM, two_mul_pathCount_eq_oddPartsCount]

end Papers.arxiv_2512_05890
end
