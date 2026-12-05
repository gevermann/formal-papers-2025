module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Lhomme, Nicolas Catusse, Nadia
   Brauner, "On the convergence of computational methods for the online bin stretching problem",
   arXiv:2506.17271, https://arxiv.org/abs/2506.17271. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.List
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Order.Lattice.Nat

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Online Bin Stretching and Computational Bound Games

This module defines the online bin stretching problem, its optimal stretching factor `v*`,
the finite lower bound game (`ℓ_g`) and upper bound game (`u_g`), and the scaling parameters
`g'` from Sections 1 and 2 of Lhomme, Catusse, and Brauner (arXiv:2506.17271).
-/

namespace Papers.arxiv_2506_17271

public section

noncomputable section

/-! ### Offline bin packing predicate -/

/-- A finite sequence of items `I` fits into `m` bins of capacity `cap` if there exists an
assignment of items to bins such that the total size in every bin is at most `cap`. -/
def FitsInBins {α : Type*} [AddCommMonoid α] [LE α] (m : ℕ) (cap : α) (I : List α) : Prop :=
  ∃ assign : Fin I.length → Fin m,
    ∀ b : Fin m, (∑ i ∈ Finset.univ.filter (fun i => assign i = b), I[i]) ≤ cap

lemma fitsInBins_def {α : Type*} [AddCommMonoid α] [LE α] (m : ℕ) (cap : α) (I : List α) :
    FitsInBins m cap I ↔
      ∃ assign : Fin I.length → Fin m,
        ∀ b : Fin m, (∑ i ∈ Finset.univ.filter (fun i => assign i = b), I[i]) ≤ cap := by
  rfl

@[simp]
lemma fitsInBins_nil {α : Type*} [AddCommMonoid α] [Preorder α] {m : ℕ} {cap : α}
    (hcap : 0 ≤ cap) : FitsInBins m cap ([] : List α) := by
  exact ⟨fun i => Fin.elim0 i, fun _ => by simpa using hcap⟩

lemma FitsInBins.mono_cap {α : Type*} [AddCommMonoid α] [Preorder α] {m : ℕ} {c₁ c₂ : α}
    {I : List α} (h : FitsInBins m c₁ I) (hc : c₁ ≤ c₂) : FitsInBins m c₂ I := by
  rcases h with ⟨assign, hassign⟩
  exact ⟨assign, fun b => (hassign b).trans hc⟩

private lemma list_sum_eq_fin_sum {α : Type*} [AddCommMonoid α] (I : List α) :
    I.sum = ∑ i : Fin I.length, I[i] := by
  induction I with
  | nil => simp
  | cons a l ih =>
    rw [List.sum_cons, ih]
    exact (Fin.sum_univ_succ (fun i : Fin (l.length + 1) => (a :: l)[i])).symm

lemma FitsInBins.sum_le_nat {m cap : ℕ} {I : List ℕ} (h : FitsInBins m cap I) :
    I.sum ≤ m * cap := by
  rcases h with ⟨assign, hassign⟩
  rw [list_sum_eq_fin_sum]
  have hpart :
      ∑ i : Fin I.length, I[i] =
        ∑ b : Fin m, ∑ i ∈ Finset.univ.filter (fun i => assign i = b), I[i] := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := assign) (fun _ _ => Finset.mem_univ _)]
  rw [hpart]
  calc ∑ b : Fin m, ∑ i ∈ Finset.univ.filter (fun i => assign i = b), I[i]
      ≤ ∑ _b : Fin m, cap := Finset.sum_le_sum fun b _ => hassign b
    _ = m * cap := by simp

lemma FitsInBins.sum_le_real {m : ℕ} {cap : ℝ} {I : List ℝ} (h : FitsInBins m cap I) :
    I.sum ≤ (m : ℝ) * cap := by
  rcases h with ⟨assign, hassign⟩
  rw [list_sum_eq_fin_sum]
  have hpart :
      ∑ i : Fin I.length, I[i] =
        ∑ b : Fin m, ∑ i ∈ Finset.univ.filter (fun i => assign i = b), I[i] := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := assign) (fun _ _ => Finset.mem_univ _)]
  rw [hpart]
  calc ∑ b : Fin m, ∑ i ∈ Finset.univ.filter (fun i => assign i = b), I[i]
      ≤ ∑ _b : Fin m, cap := Finset.sum_le_sum fun b _ => hassign b
    _ = (m : ℝ) * cap := by simp

lemma FitsInBins.mem_le_nat {m cap : ℕ} {I : List ℕ} (h : FitsInBins m cap I)
    {x : ℕ} (hx : x ∈ I) : x ≤ cap := by
  rcases h with ⟨assign, hassign⟩
  rcases List.mem_iff_getElem.mp hx with ⟨k, hk, rfl⟩
  let i : Fin I.length := ⟨k, hk⟩
  have hmem : i ∈ Finset.univ.filter (fun j => assign j = assign i) := by simp
  calc I[k] = I[i] := rfl
    _ ≤ ∑ j ∈ Finset.univ.filter (fun j => assign j = assign i), I[j] :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
    _ ≤ cap := hassign (assign i)

lemma FitsInBins.mem_le_real {m : ℕ} {cap : ℝ} {I : List ℝ} (h : FitsInBins m cap I)
    (hnn : ∀ x ∈ I, 0 ≤ x) {x : ℝ} (hx : x ∈ I) : x ≤ cap := by
  rcases h with ⟨assign, hassign⟩
  rcases List.mem_iff_getElem.mp hx with ⟨k, hk, rfl⟩
  let i : Fin I.length := ⟨k, hk⟩
  have hmem : i ∈ Finset.univ.filter (fun j => assign j = assign i) := by simp
  calc I[k] = I[i] := rfl
    _ ≤ ∑ j ∈ Finset.univ.filter (fun j => assign j = assign i), I[j] :=
      Finset.single_le_sum (fun j _ => hnn _ (List.getElem_mem j.isLt)) hmem
    _ ≤ cap := hassign (assign i)

private lemma sublist_exists_emb {α : Type*} {J I : List α} (h : List.Sublist J I) :
    ∃ f : Fin J.length ↪ Fin I.length, ∀ i : Fin J.length, I[f i] = J[i] := by
  induction h with
  | slnil => exact ⟨⟨Fin.elim0, fun i => Fin.elim0 i⟩, fun i => Fin.elim0 i⟩
  | cons a _ ih =>
    rcases ih with ⟨f, hf⟩
    refine ⟨⟨fun i => (f i).succ, fun i j hij => f.injective (Fin.succ_injective _ hij)⟩,
      fun i => ?_⟩
    exact hf i
  | cons_cons a _ ih =>
    rcases ih with ⟨f, hf⟩
    refine ⟨⟨Fin.cases 0 (fun i => (f i).succ), ?_⟩, ?_⟩
    · intro i j
      refine Fin.cases ?_ ?_ i <;> refine Fin.cases ?_ ?_ j
      · intro _; rfl
      · intro k hij; exact absurd hij.symm (Fin.succ_ne_zero _)
      · intro k hij; exact absurd hij (Fin.succ_ne_zero _)
      · intro k l hij
        simp only [Fin.cases_succ] at hij
        exact congrArg Fin.succ (f.injective (Fin.succ_injective _ hij))
    · intro i
      refine Fin.cases ?_ ?_ i
      · rfl
      · intro k; exact hf k

lemma FitsInBins.sublist_nat {m cap : ℕ} {J I : List ℕ} (h : FitsInBins m cap I)
    (hJI : List.Sublist J I) : FitsInBins m cap J := by
  rcases h with ⟨assign, hassign⟩
  rcases sublist_exists_emb hJI with ⟨f, hf⟩
  refine ⟨fun i => assign (f i), fun b => ?_⟩
  have hsum :
      ∑ i ∈ Finset.univ.filter (fun i => assign (f i) = b), J[i] =
        ∑ j ∈ (Finset.univ.filter (fun i => assign (f i) = b)).map f, I[j] := by
    rw [Finset.sum_map]
    exact Finset.sum_congr rfl fun i _ => (hf i).symm
  rw [hsum]
  refine (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.zero_le _)).trans (hassign b)
  intro j hj
  rcases Finset.mem_map.mp hj with ⟨i, hi, rfl⟩
  simpa using hi

lemma FitsInBins.sublist_real {m : ℕ} {cap : ℝ} {J I : List ℝ} (h : FitsInBins m cap I)
    (hnn : ∀ x ∈ I, 0 ≤ x) (hJI : List.Sublist J I) : FitsInBins m cap J := by
  rcases h with ⟨assign, hassign⟩
  rcases sublist_exists_emb hJI with ⟨f, hf⟩
  refine ⟨fun i => assign (f i), fun b => ?_⟩
  have hsum :
      ∑ i ∈ Finset.univ.filter (fun i => assign (f i) = b), J[i] =
        ∑ j ∈ (Finset.univ.filter (fun i => assign (f i) = b)).map f, I[j] := by
    rw [Finset.sum_map]
    exact Finset.sum_congr rfl fun i _ => (hf i).symm
  rw [hsum]
  refine (Finset.sum_le_sum_of_subset_of_nonneg ?_
    (fun j _ _ => hnn _ (List.getElem_mem j.isLt))).trans (hassign b)
  intro j hj
  rcases Finset.mem_map.mp hj with ⟨i, hi, rfl⟩
  simpa using hi

lemma FitsInBins.cast_real {m cap : ℕ} {I : List ℕ} (h : FitsInBins m cap I) :
    FitsInBins m (cap : ℝ) (I.map Nat.cast) := by
  rcases h with ⟨assign, hassign⟩
  let e : Fin (I.map (Nat.cast : ℕ → ℝ)).length ≃ Fin I.length :=
    finCongr (List.length_map _)
  refine ⟨fun i => assign (e i), fun b => ?_⟩
  have hsum :
      ∑ i ∈ Finset.univ.filter (fun i => assign (e i) = b), (I.map (Nat.cast : ℕ → ℝ))[i] =
        ((∑ j ∈ Finset.univ.filter (fun j => assign j = b), I[j] : ℕ) : ℝ) := by
    rw [Nat.cast_sum]
    refine Finset.sum_bij (fun i _ => e i) ?_ ?_ ?_ ?_
    · intro i hi; simpa using hi
    · intro i₁ _ i₂ _ h; exact e.injective h
    · intro j hj
      refine ⟨e.symm j, ?_, e.apply_symm_apply j⟩
      simpa using hj
    · intro i _
      simp [e]
  rw [hsum]
  exact_mod_cast hassign b

lemma fitsInBins_scale_pos {m : ℕ} {cap c : ℝ} (hc : 0 < c) {I : List ℝ} :
    FitsInBins m cap I ↔ FitsInBins m (c * cap) (I.map (c * ·)) := by
  let e : Fin (I.map (c * ·)).length ≃ Fin I.length := finCongr (List.length_map _)
  constructor
  · rintro ⟨assign, hassign⟩
    refine ⟨fun i => assign (e i), fun b => ?_⟩
    have hsum :
        ∑ i ∈ Finset.univ.filter (fun i => assign (e i) = b), (I.map (c * ·))[i] =
          c * ∑ j ∈ Finset.univ.filter (fun j => assign j = b), I[j] := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun i _ => e i) ?_ ?_ ?_ ?_
      · intro i hi; simpa using hi
      · intro i₁ _ i₂ _ h; exact e.injective h
      · intro j hj; exact ⟨e.symm j, by simpa using hj, e.apply_symm_apply j⟩
      · intro i _; simp [e]
    rw [hsum]
    exact mul_le_mul_of_nonneg_left (hassign b) hc.le
  · rintro ⟨assign, hassign⟩
    refine ⟨fun j => assign (e.symm j), fun b => ?_⟩
    have hsum :
        c * ∑ j ∈ Finset.univ.filter (fun j => assign (e.symm j) = b), I[j] =
          ∑ i ∈ Finset.univ.filter (fun i => assign i = b), (I.map (c * ·))[i] := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun j _ => e.symm j) ?_ ?_ ?_ ?_
      · intro j hj; simpa using hj
      · intro j₁ _ j₂ _ h; exact e.symm.injective h
      · intro i hi; exact ⟨e i, by simpa using hi, e.symm_apply_apply i⟩
      · intro j _; simp [e]
    exact le_of_mul_le_mul_left (hsum.symm ▸ hassign b) hc

lemma FitsInBins.div_pos {m : ℕ} {cap c : ℝ} (hc : 0 < c) {I : List ℝ}
    (h : FitsInBins m cap I) : FitsInBins m (cap / c) (I.map (· / c)) := by
  have h1 := (fitsInBins_scale_pos (inv_pos.mpr hc)).mp h
  simpa [div_eq_inv_mul] using h1

/-! ### Maximum bin load helpers -/

private lemma fin_univ_nonempty {m : ℕ} (hm : 0 < m) : (Finset.univ : Finset (Fin m)).Nonempty :=
  ⟨⟨0, hm⟩, Finset.mem_univ _⟩

/-- Maximum real load across `m` bins (`0` when `m = 0`). -/
def maxLoad {m : ℕ} (loads : Fin m → ℝ) : ℝ :=
  if h : 0 < m then Finset.univ.sup' (fin_univ_nonempty h) loads else 0

lemma le_maxLoad {m : ℕ} (loads : Fin m → ℝ) (b : Fin m) : loads b ≤ maxLoad loads := by
  have hm : 0 < m := Fin.pos b
  rw [maxLoad, dite_eq_left hm]
  exact Finset.le_sup' loads (Finset.mem_univ b)

lemma maxLoad_le_iff {m : ℕ} (hm : 0 < m) (loads : Fin m → ℝ) (c : ℝ) :
    maxLoad loads ≤ c ↔ ∀ b : Fin m, loads b ≤ c := by
  rw [maxLoad, dite_eq_left hm, Finset.sup'_le_iff]
  simp

lemma exists_eq_maxLoad {m : ℕ} (hm : 0 < m) (loads : Fin m → ℝ) :
    ∃ b : Fin m, loads b = maxLoad loads := by
  rw [maxLoad, dite_eq_left hm]
  rcases Finset.exists_mem_eq_sup' (fin_univ_nonempty hm) loads with ⟨b, _, hb⟩
  exact ⟨b, hb.symm⟩

@[simp]
lemma maxLoad_zero {m : ℕ} : maxLoad (fun _ : Fin m => (0 : ℝ)) = 0 := by
  by_cases hm : 0 < m
  · exact le_antisymm ((maxLoad_le_iff hm _ 0).mpr fun _ => le_rfl)
      (le_maxLoad (fun _ : Fin m => (0 : ℝ)) ⟨0, hm⟩)
  · simp [maxLoad, hm]

lemma maxLoad_nonneg {m : ℕ} {loads : Fin m → ℝ} (h : ∀ b, 0 ≤ loads b) :
    0 ≤ maxLoad loads := by
  by_cases hm : 0 < m
  · exact (h ⟨0, hm⟩).trans (le_maxLoad loads ⟨0, hm⟩)
  · simp [maxLoad, hm]

/-- Maximum natural-number load across `m` bins (`0` when `m = 0`). -/
def maxLoadNat {m : ℕ} (loads : Fin m → ℕ) : ℕ :=
  if h : 0 < m then Finset.univ.sup' (fin_univ_nonempty h) loads else 0

lemma le_maxLoadNat {m : ℕ} (loads : Fin m → ℕ) (b : Fin m) : loads b ≤ maxLoadNat loads := by
  have hm : 0 < m := Fin.pos b
  rw [maxLoadNat, dite_eq_left hm]
  exact Finset.le_sup' loads (Finset.mem_univ b)

lemma maxLoadNat_le_iff {m : ℕ} (hm : 0 < m) (loads : Fin m → ℕ) (c : ℕ) :
    maxLoadNat loads ≤ c ↔ ∀ b : Fin m, loads b ≤ c := by
  rw [maxLoadNat, dite_eq_left hm, Finset.sup'_le_iff]
  simp

lemma exists_eq_maxLoadNat {m : ℕ} (hm : 0 < m) (loads : Fin m → ℕ) :
    ∃ b : Fin m, loads b = maxLoadNat loads := by
  rw [maxLoadNat, dite_eq_left hm]
  rcases Finset.exists_mem_eq_sup' (fin_univ_nonempty hm) loads with ⟨b, _, hb⟩
  exact ⟨b, hb.symm⟩

@[simp]
lemma maxLoadNat_zero {m : ℕ} : maxLoadNat (fun _ : Fin m => (0 : ℕ)) = 0 := by
  by_cases hm : 0 < m
  · exact Nat.le_zero.mp ((maxLoadNat_le_iff hm _ 0).mpr fun _ => le_rfl)
  · simp [maxLoadNat, hm]

lemma maxLoadNat_le_sum {m : ℕ} (loads : Fin m → ℕ) :
    maxLoadNat loads ≤ ∑ b : Fin m, loads b := by
  by_cases hm : 0 < m
  · exact (maxLoadNat_le_iff hm loads _).mpr fun b =>
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)
  · simp [maxLoadNat, hm]

/-! ### Online bin stretching problem ($\mathcal{I}$, $\mathcal{A}$, $r(A)$, $v^*$) -/

/-- Valid input item sequences $\mathcal{I}$ for `m`-bin online bin stretching: finite
sequences of nonnegative real item sizes that fit into `m` bins of unit size. -/
def ValidInput (m : ℕ) (I : List ℝ) : Prop :=
  (∀ x ∈ I, 0 ≤ x) ∧ FitsInBins m (1 : ℝ) I

lemma validInput_def (m : ℕ) (I : List ℝ) :
    ValidInput m I ↔ (∀ x ∈ I, 0 ≤ x) ∧ FitsInBins m (1 : ℝ) I := by rfl

@[simp]
lemma validInput_nil (m : ℕ) : ValidInput m [] := by
  exact ⟨fun _ h => by simp at h, fitsInBins_nil zero_le_one⟩

lemma ValidInput.nonneg {m : ℕ} {I : List ℝ} (h : ValidInput m I) : ∀ x ∈ I, 0 ≤ x := h.1

lemma ValidInput.fits {m : ℕ} {I : List ℝ} (h : ValidInput m I) : FitsInBins m (1 : ℝ) I := h.2

lemma ValidInput.sum_le {m : ℕ} {I : List ℝ} (h : ValidInput m I) : I.sum ≤ m := by
  simpa using h.2.sum_le_real

lemma ValidInput.mem_le_one {m : ℕ} {I : List ℝ} (h : ValidInput m I) {x : ℝ} (hx : x ∈ I) :
    x ≤ 1 := h.2.mem_le_real h.1 hx

lemma ValidInput.sublist {m : ℕ} {J I : List ℝ} (h : ValidInput m I) (hJI : List.Sublist J I) :
    ValidInput m J := by
  exact ⟨fun x hx => h.1 x (hJI.subset hx), h.2.sublist_real h.1 hJI⟩

/-- An online bin stretching algorithm $A \in \mathcal{A}$ for `m` bins: given the history of
previously revealed items and the current item size, it outputs the bin index in `Fin m`. -/
abbrev OnlineAlgorithm (m : ℕ) := List ℝ → ℝ → Fin m

private def runOnlineState {m : ℕ} (A : OnlineAlgorithm m) (I : List ℝ) :
    List ℝ × (Fin m → ℝ) :=
  I.foldl (fun st x =>
    let j := A st.1 x
    (st.1 ++ [x], Function.update st.2 j (st.2 j + x))) ([], fun _ => 0)

private lemma runOnlineState_append_singleton {m : ℕ} (A : OnlineAlgorithm m) (I : List ℝ)
    (x : ℝ) :
    runOnlineState A (I ++ [x]) =
      (let st := runOnlineState A I
       let j := A st.1 x
       (st.1 ++ [x], Function.update st.2 j (st.2 j + x))) := by
  rw [runOnlineState, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rfl

private lemma runOnlineState_fst {m : ℕ} (A : OnlineAlgorithm m) (I : List ℝ) :
    (runOnlineState A I).1 = I := by
  induction I using List.reverseRecOn with
  | nil => rfl
  | append_singleton l x ih =>
    rw [runOnlineState_append_singleton]
    dsimp only
    rw [ih]

/-- Bin loads after executing an online algorithm `A` on the item sequence `I`. -/
def runOnlineLoads {m : ℕ} (A : OnlineAlgorithm m) (I : List ℝ) : Fin m → ℝ :=
  (runOnlineState A I).2

@[simp]
lemma runOnlineLoads_nil {m : ℕ} (A : OnlineAlgorithm m) :
    runOnlineLoads A [] = fun _ => 0 := by rfl

@[simp]
lemma runOnlineLoads_append_singleton {m : ℕ} (A : OnlineAlgorithm m) (I : List ℝ) (x : ℝ) :
    runOnlineLoads A (I ++ [x]) =
      Function.update (runOnlineLoads A I) (A I x) (runOnlineLoads A I (A I x) + x) := by
  rw [runOnlineLoads, runOnlineState_append_singleton]
  dsimp only
  rw [runOnlineState_fst]
  rfl

lemma runOnlineLoads_nonneg {m : ℕ} (A : OnlineAlgorithm m) {I : List ℝ}
    (hnn : ∀ x ∈ I, 0 ≤ x) (b : Fin m) : 0 ≤ runOnlineLoads A I b := by
  induction I using List.reverseRecOn with
  | nil => simp
  | append_singleton l x ih =>
    rw [runOnlineLoads_append_singleton]
    have hnn_l : ∀ y ∈ l, 0 ≤ y := fun y hy => hnn y (List.mem_append_left _ hy)
    have hx : 0 ≤ x := hnn x (by simp)
    by_cases hb : b = A l x
    · subst hb; simp; linarith [ih hnn_l]
    · simp [Function.update_of_ne hb, ih hnn_l]

lemma sum_runOnlineLoads {m : ℕ} (A : OnlineAlgorithm m) (I : List ℝ) :
    ∑ b : Fin m, runOnlineLoads A I b = I.sum := by
  induction I using List.reverseRecOn with
  | nil => simp
  | append_singleton l x ih =>
    rw [runOnlineLoads_append_singleton, List.sum_append, List.sum_singleton]
    have hupd :
        ∑ b : Fin m, Function.update (runOnlineLoads A l) (A l x)
            (runOnlineLoads A l (A l x) + x) b =
          (∑ b : Fin m, runOnlineLoads A l b) + x := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (A l x)),
          ← Finset.add_sum_erase _ (runOnlineLoads A l) (Finset.mem_univ (A l x))]
      simp only [Function.update_self]
      have herase :
          ∑ b ∈ Finset.univ.erase (A l x),
            Function.update (runOnlineLoads A l) (A l x) (runOnlineLoads A l (A l x) + x) b =
          ∑ b ∈ Finset.univ.erase (A l x), runOnlineLoads A l b := by
        refine Finset.sum_congr rfl fun b hb => ?_
        exact Function.update_of_ne (Finset.ne_of_mem_erase hb) _ _
      rw [herase]
      ring
    rw [hupd, ih]

/-- The load $A(I)$ of the fullest bin after packing `I` according to `A`. -/
def onlineMakespan {m : ℕ} (A : OnlineAlgorithm m) (I : List ℝ) : ℝ :=
  maxLoad (runOnlineLoads A I)

lemma onlineMakespan_def {m : ℕ} (A : OnlineAlgorithm m) (I : List ℝ) :
    onlineMakespan A I = maxLoad (runOnlineLoads A I) := by rfl

@[simp]
lemma onlineMakespan_nil {m : ℕ} (A : OnlineAlgorithm m) : onlineMakespan A [] = 0 := by
  simp [onlineMakespan]

lemma onlineMakespan_nonneg {m : ℕ} (A : OnlineAlgorithm m) {I : List ℝ}
    (hnn : ∀ x ∈ I, 0 ≤ x) : 0 ≤ onlineMakespan A I :=
  maxLoad_nonneg (runOnlineLoads_nonneg A hnn)

lemma onlineMakespan_le_sum {m : ℕ} (A : OnlineAlgorithm m) {I : List ℝ}
    (hnn : ∀ x ∈ I, 0 ≤ x) : onlineMakespan A I ≤ I.sum := by
  by_cases hm : 0 < m
  · rw [onlineMakespan, maxLoad_le_iff hm]
    intro b
    rw [← sum_runOnlineLoads A I]
    exact Finset.single_le_sum (fun b' _ => runOnlineLoads_nonneg A hnn b') (Finset.mem_univ b)
  · rw [onlineMakespan, maxLoad, dite_eq_right hm]
    exact List.sum_nonneg hnn

lemma onlineMakespan_le_bins {m : ℕ} (A : OnlineAlgorithm m) {I : List ℝ}
    (hI : ValidInput m I) : onlineMakespan A I ≤ m :=
  (onlineMakespan_le_sum A hI.1).trans hI.sum_le

/-- The stretching factor $r(A) = \sup_{I \in \mathcal{I}} A(I)$ of an online algorithm `A`. -/
def stretchingFactor {m : ℕ} (A : OnlineAlgorithm m) : ℝ :=
  sSup { v : ℝ | ∃ I : List ℝ, ValidInput m I ∧ v = onlineMakespan A I }

lemma stretchingFactor_def {m : ℕ} (A : OnlineAlgorithm m) :
    stretchingFactor A =
      sSup { v : ℝ | ∃ I : List ℝ, ValidInput m I ∧ v = onlineMakespan A I } := by rfl

private lemma stretchingFactor_set_nonempty {m : ℕ} (A : OnlineAlgorithm m) :
    { v : ℝ | ∃ I : List ℝ, ValidInput m I ∧ v = onlineMakespan A I }.Nonempty :=
  ⟨0, [], validInput_nil m, (onlineMakespan_nil A).symm⟩

private lemma stretchingFactor_set_bddAbove {m : ℕ} (A : OnlineAlgorithm m) :
    BddAbove { v : ℝ | ∃ I : List ℝ, ValidInput m I ∧ v = onlineMakespan A I } :=
  ⟨m, by rintro v ⟨I, hI, rfl⟩; exact onlineMakespan_le_bins A hI⟩

lemma onlineMakespan_le_stretchingFactor {m : ℕ} (A : OnlineAlgorithm m) {I : List ℝ}
    (hI : ValidInput m I) : onlineMakespan A I ≤ stretchingFactor A :=
  le_csSup (stretchingFactor_set_bddAbove A) ⟨I, hI, rfl⟩

lemma stretchingFactor_le_iff {m : ℕ} (A : OnlineAlgorithm m) (c : ℝ) :
    stretchingFactor A ≤ c ↔ ∀ I : List ℝ, ValidInput m I → onlineMakespan A I ≤ c := by
  rw [stretchingFactor, csSup_le_iff (stretchingFactor_set_bddAbove A)
    (stretchingFactor_set_nonempty A)]
  constructor
  · intro h I hI; exact h _ ⟨I, hI, rfl⟩
  · rintro h _ ⟨I, hI, rfl⟩; exact h I hI

lemma stretchingFactor_nonneg {m : ℕ} (A : OnlineAlgorithm m) : 0 ≤ stretchingFactor A := by
  have h := onlineMakespan_le_stretchingFactor A (validInput_nil m)
  simpa using h

/-- The optimal stretching factor $v^* = \inf_{A \in \mathcal{A}} r(A)$ for `m` bins. -/
def optStretchingFactor (m : ℕ) : ℝ :=
  sInf { r : ℝ | ∃ A : OnlineAlgorithm m, r = stretchingFactor A }

lemma optStretchingFactor_def (m : ℕ) :
    optStretchingFactor m =
      sInf { r : ℝ | ∃ A : OnlineAlgorithm m, r = stretchingFactor A } := by rfl

private lemma optStretchingFactor_set_nonempty {m : ℕ} (hm : 0 < m) :
    { r : ℝ | ∃ A : OnlineAlgorithm m, r = stretchingFactor A }.Nonempty :=
  ⟨stretchingFactor (fun _ _ => ⟨0, hm⟩), fun _ _ => ⟨0, hm⟩, rfl⟩

private lemma optStretchingFactor_set_bddBelow (m : ℕ) :
    BddBelow { r : ℝ | ∃ A : OnlineAlgorithm m, r = stretchingFactor A } :=
  ⟨0, by rintro r ⟨A, rfl⟩; exact stretchingFactor_nonneg A⟩

lemma optStretchingFactor_le_stretchingFactor {m : ℕ} (A : OnlineAlgorithm m) :
    optStretchingFactor m ≤ stretchingFactor A :=
  csInf_le (optStretchingFactor_set_bddBelow m) ⟨A, rfl⟩

lemma le_optStretchingFactor_iff {m : ℕ} (hm : 0 < m) (c : ℝ) :
    c ≤ optStretchingFactor m ↔ ∀ A : OnlineAlgorithm m, c ≤ stretchingFactor A := by
  rw [optStretchingFactor, le_csInf_iff (optStretchingFactor_set_bddBelow m)
    (optStretchingFactor_set_nonempty hm)]
  constructor
  · intro h A; exact h _ ⟨A, rfl⟩
  · rintro h _ ⟨A, rfl⟩; exact h A

/-! ### Lower bound game (Section 1.1) -/

/-- Valid item sequences for the lower bound game with `m` bins and granularity `g`: integer
items in `{1, ..., g}` (representing sizes `x / g`) fitting into `m` bins of capacity `g`. -/
def ValidLBInput (m g : ℕ) (I : List ℕ) : Prop :=
  (∀ x ∈ I, 1 ≤ x ∧ x ≤ g) ∧ FitsInBins m g I

lemma validLBInput_def (m g : ℕ) (I : List ℕ) :
    ValidLBInput m g I ↔ (∀ x ∈ I, 1 ≤ x ∧ x ≤ g) ∧ FitsInBins m g I := by rfl

@[simp]
lemma validLBInput_nil (m g : ℕ) : ValidLBInput m g [] := by
  exact ⟨fun _ h => by simp at h, fitsInBins_nil (Nat.zero_le g)⟩

lemma ValidLBInput.sum_le {m g : ℕ} {I : List ℕ} (h : ValidLBInput m g I) :
    I.sum ≤ m * g := h.2.sum_le_nat

lemma ValidLBInput.toValidInput {m g : ℕ} (hg : 0 < g) {I : List ℕ} (h : ValidLBInput m g I) :
    ValidInput m (I.map (fun x : ℕ => (x : ℝ) / g)) := by
  refine ⟨?_, ?_⟩
  · intro y hy
    rcases List.mem_map.mp hy with ⟨x, _, rfl⟩
    positivity
  · have hg' : (0 : ℝ) < g := Nat.cast_pos.mpr hg
    have h1 := h.2.cast_real.div_pos hg'
    rw [div_self hg'.ne', List.map_map] at h1
    exact h1

/-- An algorithm strategy in the lower bound game for `m` bins. -/
abbrev LBAlgorithm (m : ℕ) := List ℕ → ℕ → Fin m

private def runLBState {m : ℕ} (A : LBAlgorithm m) (I : List ℕ) : List ℕ × (Fin m → ℕ) :=
  I.foldl (fun st x =>
    let j := A st.1 x
    (st.1 ++ [x], Function.update st.2 j (st.2 j + x))) ([], fun _ => 0)

private lemma runLBState_append_singleton {m : ℕ} (A : LBAlgorithm m) (I : List ℕ) (x : ℕ) :
    runLBState A (I ++ [x]) =
      (let st := runLBState A I
       let j := A st.1 x
       (st.1 ++ [x], Function.update st.2 j (st.2 j + x))) := by
  rw [runLBState, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rfl

private lemma runLBState_fst {m : ℕ} (A : LBAlgorithm m) (I : List ℕ) :
    (runLBState A I).1 = I := by
  induction I using List.reverseRecOn with
  | nil => rfl
  | append_singleton l x ih =>
    rw [runLBState_append_singleton]
    dsimp only
    rw [ih]

/-- Integer bin loads (in units of `1 / g`) after running `A` on `I`. -/
def runLBLoads {m : ℕ} (A : LBAlgorithm m) (I : List ℕ) : Fin m → ℕ :=
  (runLBState A I).2

@[simp]
lemma runLBLoads_nil {m : ℕ} (A : LBAlgorithm m) : runLBLoads A [] = fun _ => 0 := by rfl

@[simp]
lemma runLBLoads_append_singleton {m : ℕ} (A : LBAlgorithm m) (I : List ℕ) (x : ℕ) :
    runLBLoads A (I ++ [x]) =
      Function.update (runLBLoads A I) (A I x) (runLBLoads A I (A I x) + x) := by
  rw [runLBLoads, runLBState_append_singleton]
  dsimp only
  rw [runLBState_fst]
  rfl

lemma sum_runLBLoads {m : ℕ} (A : LBAlgorithm m) (I : List ℕ) :
    ∑ b : Fin m, runLBLoads A I b = I.sum := by
  induction I using List.reverseRecOn with
  | nil => simp
  | append_singleton l x ih =>
    rw [runLBLoads_append_singleton, List.sum_append, List.sum_singleton]
    have hupd :
        ∑ b : Fin m, Function.update (runLBLoads A l) (A l x)
            (runLBLoads A l (A l x) + x) b =
          (∑ b : Fin m, runLBLoads A l b) + x := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (A l x)),
          ← Finset.add_sum_erase _ (runLBLoads A l) (Finset.mem_univ (A l x))]
      simp only [Function.update_self]
      have herase :
          ∑ b ∈ Finset.univ.erase (A l x),
            Function.update (runLBLoads A l) (A l x) (runLBLoads A l (A l x) + x) b =
          ∑ b ∈ Finset.univ.erase (A l x), runLBLoads A l b :=
        Finset.sum_congr rfl fun b hb =>
          Function.update_of_ne (Finset.ne_of_mem_erase hb) _ _
      rw [herase]
      omega
    rw [hupd, ih]

/-- Fullest bin load (in integer units of `1 / g`) of LB strategy `A` on `I`. -/
def lbMakespanNat {m : ℕ} (A : LBAlgorithm m) (I : List ℕ) : ℕ :=
  maxLoadNat (runLBLoads A I)

lemma lbMakespanNat_def {m : ℕ} (A : LBAlgorithm m) (I : List ℕ) :
    lbMakespanNat A I = maxLoadNat (runLBLoads A I) := by rfl

lemma lbMakespanNat_le_mul {m g : ℕ} (A : LBAlgorithm m) {I : List ℕ}
    (hI : ValidLBInput m g I) : lbMakespanNat A I ≤ m * g :=
  (maxLoadNat_le_sum _).trans ((sum_runLBLoads A I).le.trans hI.sum_le)

/-- Worst-case integer makespan of LB strategy `A` at granularity `g`. -/
def lbAlgMakespanNat {m : ℕ} (g : ℕ) (A : LBAlgorithm m) : ℕ :=
  sSup { k : ℕ | ∃ I : List ℕ, ValidLBInput m g I ∧ k = lbMakespanNat A I }

private lemma lbAlgMakespanNat_set_nonempty {m : ℕ} (g : ℕ) (A : LBAlgorithm m) :
    { k : ℕ | ∃ I : List ℕ, ValidLBInput m g I ∧ k = lbMakespanNat A I }.Nonempty :=
  ⟨0, [], validLBInput_nil m g, by simp [lbMakespanNat]⟩

private lemma lbAlgMakespanNat_set_bddAbove {m : ℕ} (g : ℕ) (A : LBAlgorithm m) :
    BddAbove { k : ℕ | ∃ I : List ℕ, ValidLBInput m g I ∧ k = lbMakespanNat A I } :=
  ⟨m * g, by rintro k ⟨I, hI, rfl⟩; exact lbMakespanNat_le_mul A hI⟩

lemma lbMakespanNat_le_lbAlgMakespanNat {m g : ℕ} (A : LBAlgorithm m) {I : List ℕ}
    (hI : ValidLBInput m g I) : lbMakespanNat A I ≤ lbAlgMakespanNat g A :=
  le_csSup (lbAlgMakespanNat_set_bddAbove g A) ⟨I, hI, rfl⟩

lemma lbAlgMakespanNat_le_iff {m g : ℕ} (A : LBAlgorithm m) (c : ℕ) :
    lbAlgMakespanNat g A ≤ c ↔ ∀ I : List ℕ, ValidLBInput m g I → lbMakespanNat A I ≤ c := by
  rw [lbAlgMakespanNat, csSup_le_iff (lbAlgMakespanNat_set_bddAbove g A)
    (lbAlgMakespanNat_set_nonempty g A)]
  constructor
  · intro h I hI; exact h _ ⟨I, hI, rfl⟩
  · rintro h _ ⟨I, hI, rfl⟩; exact h I hI

/-- Integer minimax value of the lower bound game for `m` bins and granularity `g`. -/
def lbValueNat (m g : ℕ) : ℕ :=
  sInf { k : ℕ | ∃ A : LBAlgorithm m, k = lbAlgMakespanNat g A }

/-- Minimax value $\ell_g$ of the lower bound game for `m` bins and granularity `g`. -/
def lbValue (m g : ℕ) : ℝ :=
  (lbValueNat m g : ℝ) / g

lemma lbValue_def (m g : ℕ) : lbValue m g = (lbValueNat m g : ℝ) / g := by rfl

lemma lbValueNat_le {m g : ℕ} (A : LBAlgorithm m) : lbValueNat m g ≤ lbAlgMakespanNat g A :=
  Nat.sInf_le ⟨A, rfl⟩

lemma exists_optimal_lbAlgorithm {m : ℕ} (hm : 0 < m) (g : ℕ) :
    ∃ A : LBAlgorithm m, lbAlgMakespanNat g A = lbValueNat m g := by
  have hne : { k : ℕ | ∃ A : LBAlgorithm m, k = lbAlgMakespanNat g A }.Nonempty :=
    ⟨lbAlgMakespanNat g (fun _ _ => ⟨0, hm⟩), fun _ _ => ⟨0, hm⟩, rfl⟩
  rcases Nat.sInf_mem hne with ⟨A, hA⟩
  exact ⟨A, hA.symm⟩

/-! ### Upper bound game (Section 1.2) -/

/-- Valid plays of the upper bound game for `m` bins and granularity `g`:
1. item classes fit into `m` bins of size `g - 1`,
2. total bin load-class sum `∑ (y + o)` is at most `m * g - 1`,
3. every item of class `0` triggers an overflow (`o = true`). -/
def ValidUBPlay (m g : ℕ) (P : List (ℕ × Bool)) : Prop :=
  FitsInBins m (g - 1) (P.map Prod.fst) ∧
  (P.map (fun p => p.1 + p.2.toNat)).sum ≤ m * g - 1 ∧
  (∀ p ∈ P, p.1 = 0 → p.2 = true)

lemma validUBPlay_def (m g : ℕ) (P : List (ℕ × Bool)) :
    ValidUBPlay m g P ↔
      FitsInBins m (g - 1) (P.map Prod.fst) ∧
      (P.map (fun p => p.1 + p.2.toNat)).sum ≤ m * g - 1 ∧
      (∀ p ∈ P, p.1 = 0 → p.2 = true) := by rfl

@[simp]
lemma validUBPlay_nil (m g : ℕ) : ValidUBPlay m g [] := by
  exact ⟨fitsInBins_nil (Nat.zero_le _), Nat.zero_le _, fun _ h => by simp at h⟩

lemma ValidUBPlay.fits {m g : ℕ} {P : List (ℕ × Bool)} (h : ValidUBPlay m g P) :
    FitsInBins m (g - 1) (P.map Prod.fst) := h.1

lemma ValidUBPlay.sum_le {m g : ℕ} {P : List (ℕ × Bool)} (h : ValidUBPlay m g P) :
    (P.map (fun p => p.1 + p.2.toNat)).sum ≤ m * g - 1 := h.2.1

lemma ValidUBPlay.zero_overflow {m g : ℕ} {P : List (ℕ × Bool)} (h : ValidUBPlay m g P)
    {p : ℕ × Bool} (hp : p ∈ P) (h0 : p.1 = 0) : p.2 = true := h.2.2 p hp h0

lemma ValidUBPlay.sublist {m g : ℕ} {Q P : List (ℕ × Bool)} (h : ValidUBPlay m g P)
    (hQP : List.Sublist Q P) : ValidUBPlay m g Q := by
  refine ⟨h.1.sublist_nat (hQP.map _), ?_, fun p hp => h.2.2 p (hQP.subset hp)⟩
  have hle : (Q.map (fun p => p.1 + p.2.toNat)).sum ≤
      (P.map (fun p => p.1 + p.2.toNat)).sum :=
    (hQP.map _).sum_le_sum (fun _ _ => Nat.zero_le _)
  exact hle.trans h.2.1

lemma ValidUBPlay.fst_le {m g : ℕ} {P : List (ℕ × Bool)} (h : ValidUBPlay m g P)
    {p : ℕ × Bool} (hp : p ∈ P) : p.1 ≤ g - 1 :=
  h.1.mem_le_nat (List.mem_map_of_mem hp)

/-- An algorithm strategy $A^g$ for the upper bound game with `m` bins: given the history of
previous `(item class, overflow)` pairs and the incoming item class, it picks a bin in `Fin m`. -/
abbrev UBAlgorithm (m : ℕ) := List (ℕ × Bool) → ℕ → Fin m

private def runUBState {m : ℕ} (A : UBAlgorithm m) (P : List (ℕ × Bool)) :
    List (ℕ × Bool) × (Fin m → ℕ) :=
  P.foldl (fun st p =>
    let j := A st.1 p.1
    (st.1 ++ [p], Function.update st.2 j (st.2 j + p.1 + p.2.toNat))) ([], fun _ => 0)

private lemma runUBState_append_singleton {m : ℕ} (A : UBAlgorithm m) (P : List (ℕ × Bool))
    (p : ℕ × Bool) :
    runUBState A (P ++ [p]) =
      (let st := runUBState A P
       let j := A st.1 p.1
       (st.1 ++ [p], Function.update st.2 j (st.2 j + p.1 + p.2.toNat))) := by
  rw [runUBState, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rfl

private lemma runUBState_fst {m : ℕ} (A : UBAlgorithm m) (P : List (ℕ × Bool)) :
    (runUBState A P).1 = P := by
  induction P using List.reverseRecOn with
  | nil => rfl
  | append_singleton l p ih =>
    rw [runUBState_append_singleton]
    dsimp only
    rw [ih]

/-- Bin load classes after running upper-bound-game strategy `A` on play `P`. -/
def runUBLoads {m : ℕ} (A : UBAlgorithm m) (P : List (ℕ × Bool)) : Fin m → ℕ :=
  (runUBState A P).2

@[simp]
lemma runUBLoads_nil {m : ℕ} (A : UBAlgorithm m) : runUBLoads A [] = fun _ => 0 := by rfl

@[simp]
lemma runUBLoads_append_singleton {m : ℕ} (A : UBAlgorithm m) (P : List (ℕ × Bool))
    (p : ℕ × Bool) :
    runUBLoads A (P ++ [p]) =
      Function.update (runUBLoads A P) (A P p.1)
        (runUBLoads A P (A P p.1) + p.1 + p.2.toNat) := by
  rw [runUBLoads, runUBState_append_singleton]
  dsimp only
  rw [runUBState_fst]
  rfl

lemma sum_runUBLoads {m : ℕ} (A : UBAlgorithm m) (P : List (ℕ × Bool)) :
    ∑ b : Fin m, runUBLoads A P b = (P.map (fun p => p.1 + p.2.toNat)).sum := by
  induction P using List.reverseRecOn with
  | nil => simp
  | append_singleton l p ih =>
    rw [runUBLoads_append_singleton, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton]
    have hupd :
        ∑ b : Fin m, Function.update (runUBLoads A l) (A l p.1)
            (runUBLoads A l (A l p.1) + p.1 + p.2.toNat) b =
          (∑ b : Fin m, runUBLoads A l b) + (p.1 + p.2.toNat) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (A l p.1)),
          ← Finset.add_sum_erase _ (runUBLoads A l) (Finset.mem_univ (A l p.1))]
      simp only [Function.update_self]
      have herase :
          ∑ b ∈ Finset.univ.erase (A l p.1),
            Function.update (runUBLoads A l) (A l p.1)
              (runUBLoads A l (A l p.1) + p.1 + p.2.toNat) b =
          ∑ b ∈ Finset.univ.erase (A l p.1), runUBLoads A l b :=
        Finset.sum_congr rfl fun b hb =>
          Function.update_of_ne (Finset.ne_of_mem_erase hb) _ _
      rw [herase]
      omega
    rw [hupd, ih]

/-- Integer score `max_b load_b + 1` of upper-bound-game strategy `A` on play `P`. -/
def ubPlayScoreNat {m : ℕ} (A : UBAlgorithm m) (P : List (ℕ × Bool)) : ℕ :=
  maxLoadNat (runUBLoads A P) + 1

lemma ubPlayScoreNat_def {m : ℕ} (A : UBAlgorithm m) (P : List (ℕ × Bool)) :
    ubPlayScoreNat A P = maxLoadNat (runUBLoads A P) + 1 := by rfl

lemma ubPlayScoreNat_le_mul {m g : ℕ} (A : UBAlgorithm m) {P : List (ℕ × Bool)}
    (hP : ValidUBPlay m g P) : ubPlayScoreNat A P ≤ m * g + 1 := by
  rw [ubPlayScoreNat_def]
  have h1 : maxLoadNat (runUBLoads A P) ≤ m * g - 1 :=
    (maxLoadNat_le_sum _).trans ((sum_runUBLoads A P).le.trans hP.sum_le)
  omega

/-- Worst-case integer score of upper-bound-game strategy `A` at granularity `g`. -/
def ubAlgScoreNat {m : ℕ} (g : ℕ) (A : UBAlgorithm m) : ℕ :=
  sSup { k : ℕ | ∃ P : List (ℕ × Bool), ValidUBPlay m g P ∧ k = ubPlayScoreNat A P }

private lemma ubAlgScoreNat_set_nonempty {m : ℕ} (g : ℕ) (A : UBAlgorithm m) :
    { k : ℕ | ∃ P : List (ℕ × Bool), ValidUBPlay m g P ∧ k = ubPlayScoreNat A P }.Nonempty :=
  ⟨1, [], validUBPlay_nil m g, by simp [ubPlayScoreNat]⟩

private lemma ubAlgScoreNat_set_bddAbove {m : ℕ} (g : ℕ) (A : UBAlgorithm m) :
    BddAbove { k : ℕ | ∃ P : List (ℕ × Bool), ValidUBPlay m g P ∧ k = ubPlayScoreNat A P } :=
  ⟨m * g + 1, by rintro k ⟨P, hP, rfl⟩; exact ubPlayScoreNat_le_mul A hP⟩

lemma ubPlayScoreNat_le_ubAlgScoreNat {m g : ℕ} (A : UBAlgorithm m) {P : List (ℕ × Bool)}
    (hP : ValidUBPlay m g P) : ubPlayScoreNat A P ≤ ubAlgScoreNat g A :=
  le_csSup (ubAlgScoreNat_set_bddAbove g A) ⟨P, hP, rfl⟩

lemma ubAlgScoreNat_le_iff {m g : ℕ} (A : UBAlgorithm m) (c : ℕ) :
    ubAlgScoreNat g A ≤ c ↔ ∀ P : List (ℕ × Bool), ValidUBPlay m g P → ubPlayScoreNat A P ≤ c := by
  rw [ubAlgScoreNat, csSup_le_iff (ubAlgScoreNat_set_bddAbove g A)
    (ubAlgScoreNat_set_nonempty g A)]
  constructor
  · intro h P hP; exact h _ ⟨P, hP, rfl⟩
  · rintro h _ ⟨P, hP, rfl⟩; exact h P hP

/-- Stretching factor $r(A^g)$ of an upper-bound-game strategy `A` at granularity `g`. -/
def ubAlgStretchingFactor {m : ℕ} (g : ℕ) (A : UBAlgorithm m) : ℝ :=
  (ubAlgScoreNat g A : ℝ) / g

lemma ubAlgStretchingFactor_def {m : ℕ} (g : ℕ) (A : UBAlgorithm m) :
    ubAlgStretchingFactor g A = (ubAlgScoreNat g A : ℝ) / g := by rfl

/-- Integer minimax value of the upper bound game for `m` bins and granularity `g`. -/
def ubValueNat (m g : ℕ) : ℕ :=
  sInf { k : ℕ | ∃ A : UBAlgorithm m, k = ubAlgScoreNat g A }

/-- Minimax value $u_g$ of the upper bound game for `m` bins and granularity `g`. -/
def ubValue (m g : ℕ) : ℝ :=
  (ubValueNat m g : ℝ) / g

lemma ubValue_def (m g : ℕ) : ubValue m g = (ubValueNat m g : ℝ) / g := by rfl

lemma ubValueNat_le {m g : ℕ} (A : UBAlgorithm m) : ubValueNat m g ≤ ubAlgScoreNat g A :=
  Nat.sInf_le ⟨A, rfl⟩

lemma ubValue_le_ubAlgStretchingFactor {m g : ℕ} (A : UBAlgorithm m) :
    ubValue m g ≤ ubAlgStretchingFactor g A := by
  rw [ubValue, ubAlgStretchingFactor]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (ubValueNat_le A)) (Nat.cast_nonneg g)

lemma exists_optimal_ubAlgorithm {m : ℕ} (hm : 0 < m) (g : ℕ) :
    ∃ A : UBAlgorithm m, ubAlgScoreNat g A = ubValueNat m g := by
  have hne : { k : ℕ | ∃ A : UBAlgorithm m, k = ubAlgScoreNat g A }.Nonempty :=
    ⟨ubAlgScoreNat g (fun _ _ => ⟨0, hm⟩), fun _ _ => ⟨0, hm⟩, rfl⟩
  rcases Nat.sInf_mem hne with ⟨A, hA⟩
  exact ⟨A, hA.symm⟩

/-! ### Scaling parameters $h(m, g)$ and $g'(m, g)$ -/

/-- Auxiliary offline bin capacity $g(1 + \frac{m}{\sqrt{g}} + \frac{1}{g})$ from Section 2. -/
def scaledBase (m g : ℕ) : ℝ :=
  (g : ℝ) * (1 + (m : ℝ) / Real.sqrt g + 1 / (g : ℝ))

lemma scaledBase_def (m g : ℕ) :
    scaledBase m g = (g : ℝ) * (1 + (m : ℝ) / Real.sqrt g + 1 / (g : ℝ)) := by rfl

lemma scaledBase_eq {m g : ℕ} (hg : 0 < g) :
    scaledBase m g = (g : ℝ) + (m : ℝ) * Real.sqrt g + 1 := by
  have hgR : (0 : ℝ) < g := Nat.cast_pos.mpr hg
  have hsq : Real.sqrt (g : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hgR).ne'
  rw [scaledBase]
  have hmul : (g : ℝ) * ((m : ℝ) / Real.sqrt g) = (m : ℝ) * Real.sqrt g := by
    have hsq2 : Real.sqrt (g : ℝ) * Real.sqrt (g : ℝ) = (g : ℝ) :=
      Real.mul_self_sqrt hgR.le
    field_simp [hsq]
    nlinarith [hsq2]
  calc (g : ℝ) * (1 + (m : ℝ) / Real.sqrt g + 1 / (g : ℝ))
      = (g : ℝ) + (g : ℝ) * ((m : ℝ) / Real.sqrt g) + (g : ℝ) * (1 / (g : ℝ)) := by ring
    _ = (g : ℝ) + (m : ℝ) * Real.sqrt g + 1 := by rw [hmul, mul_one_div_cancel hgR.ne']

lemma scaledBase_pos {m g : ℕ} (hg : 0 < g) : 0 < scaledBase m g := by
  rw [scaledBase_eq hg]
  positivity

/-- Scaled offline bin size
$g' = g(1 + \frac{m}{\sqrt{g}} + \frac{1}{g}) + \sqrt{g(1 + \frac{m}{\sqrt{g}} + \frac{1}{g})}$
from Theorem 2.1 and Corollary 2.3. -/
def scaledGranularity (m g : ℕ) : ℝ :=
  scaledBase m g + Real.sqrt (scaledBase m g)

lemma scaledGranularity_def (m g : ℕ) :
    scaledGranularity m g = scaledBase m g + Real.sqrt (scaledBase m g) := by rfl

lemma scaledGranularity_pos {m g : ℕ} (hg : 0 < g) : 0 < scaledGranularity m g := by
  rw [scaledGranularity]
  have h := scaledBase_pos (m := m) hg
  positivity

lemma nat_le_scaledGranularity {m g : ℕ} (hg : 0 < g) : (g : ℝ) ≤ scaledGranularity m g := by
  rw [scaledGranularity, scaledBase_eq hg]
  have h1 : 0 ≤ (m : ℝ) * Real.sqrt g := by positivity
  have h2 : 0 ≤ Real.sqrt ((g : ℝ) + (m : ℝ) * Real.sqrt g + 1) := Real.sqrt_nonneg _
  linarith

/-- Integer ceiling granularity $\lceil g' \rceil$ from Theorem 2.4. -/
def ceilScaledGranularity (m g : ℕ) : ℕ :=
  ⌈scaledGranularity m g⌉₊

lemma ceilScaledGranularity_def (m g : ℕ) :
    ceilScaledGranularity m g = ⌈scaledGranularity m g⌉₊ := by rfl

lemma scaledGranularity_le_ceil (m g : ℕ) :
    scaledGranularity m g ≤ (ceilScaledGranularity m g : ℝ) :=
  Nat.le_ceil _

lemma ceilScaledGranularity_pos {m g : ℕ} (hg : 0 < g) : 0 < ceilScaledGranularity m g := by
  have h : (0 : ℝ) < (ceilScaledGranularity m g : ℝ) :=
    (scaledGranularity_pos (m := m) hg).trans_le (scaledGranularity_le_ceil m g)
  exact_mod_cast h

end

end

end Papers.arxiv_2506_17271
