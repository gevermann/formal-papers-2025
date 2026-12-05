module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarbari Mitra, Soumya Bhoumik, "On Perrin
   Cordial Labeling: A New Approach in Graph Labeling Theory", arXiv:2511.00575,
   https://arxiv.org/abs/2511.00575v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_00575.Basic
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-!
# Perrin Cordial Labeling of Path and Cycle Graphs

Formalizes Mitra and Bhoumik (`arXiv:2511.00575`, Section 2) on Perrin cordial labelings of
path graphs $P_n$ (`SimpleGraph.pathGraph n`) and cycle graphs $C_n$ (`SimpleGraph.cycleGraph n`).

## Main declarations

- `graphEdgeCount_pathGraph`, `isPerrinCordial_pathGraph`: $|E(P_n)| = n - 1$ and Perrin
  cordiality of all paths $P_n$ (Theorem 2.1, `main.tex`, lines 214–216).
- `graphEdgeCount_cycleGraph`, `even_parityOddEdgeCount_cycleGraph`: $|E(C_n)| = n$ and parity of
  odd induced edges on $C_n$ ($n \ge 3$).
- `not_isPerrinCordialLabeling_cycleGraph_two_mul_of_modEq_four`,
  `not_isPerrinCordial_cycleGraph_two_mul_of_modEq_four`: no injective labeling of $C_{2m}$ with
  edge imbalance $\varepsilon \equiv 2 \pmod 4$ is Perrin cordial, and $C_{2m}$ is not Perrin
  cordial when such a labeling exists (Lemma 2.2 `lem-cycle`, `main.tex`, lines 246–248).
- `isPerrinCordial_cycleGraph_iff`: for $n \ge 3$, $C_n$ is Perrin cordial iff $n \not\equiv 2
  \pmod 4$ (Theorem 2.3 `cycle`, `main.tex`, lines 250–252).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2511_00575

open SimpleGraph

/-! ### Auxiliary Perrin count bounds and `Fin` counting helpers -/

private lemma evenPerrinCount_bounds (n : ℕ) :
    3 * (n / 7) + 1 ≤ evenPerrinCount n ∧ evenPerrinCount n ≤ 3 * (n / 7) + 4 := by
  have h := evenPerrinCount_eq (n / 7) (n % 7) (Nat.mod_lt n (by omega))
  rw [Nat.div_add_mod] at h; split_ifs at h <;> omega

private lemma evenPerrinCount_small_range {n : ℕ} (hn4 : 4 ≤ n) (hn13 : n ≤ 13) :
    (n - 2) / 4 + 1 ≤ evenPerrinCount n ∧ evenPerrinCount n + (n - 2) / 4 < n ∧
      (n % 4 = 1 → n / 4 + 1 ≤ evenPerrinCount n ∧ evenPerrinCount n ≤ 3 * (n / 4) + 1) ∧
      (7 ≤ n → n / 4 + 2 ≤ evenPerrinCount n ∧ evenPerrinCount n + (n / 4 + 1) ≤ n) := by
  interval_cases n <;> decide

private lemma div_pos_bounds (n d : ℕ) (hd : 0 < d) :
    d * (n / d) ≤ n ∧ n ≤ d * (n / d) + (d - 1) := by
  have h1 := Nat.div_add_mod n d; have h2 := Nat.mod_lt n hd; omega

private lemma zmod_two_natCast_eq_zero_iff (k : ℕ) : (k : ZMod 2) = 0 ↔ k % 2 = 0 := by
  simp only [ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]

private lemma zmod_two_natCast_eq_one_iff (k : ℕ) : (k : ZMod 2) = 1 ↔ k % 2 = 1 := by
  have hval : ((k : ZMod 2)).val = k % 2 := ZMod.val_natCast 2 k
  rw [← (ZMod.val_injective 2).eq_iff, hval]; rfl

private lemma zmod_two_one_add_one : (1 : ZMod 2) + 1 = 0 := rfl

private lemma card_fin_filter_natCast_eq_zero (n : ℕ) :
    (Finset.univ.filter (fun i : Fin n ↦ (i.val : ZMod 2) = 0)).card = (n + 1) / 2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    have huniv : (Finset.univ : Finset (Fin (n + 1))) =
        insert (Fin.last n) (Finset.univ.map Fin.castSuccEmb) := by
      ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_map, Fin.coe_castSuccEmb,
        true_iff]
      by_cases hx : x = Fin.last n
      · exact Or.inl hx
      · exact Or.inr ⟨x.castPred hx, trivial, Fin.castSucc_castPred x hx⟩
    have hnotmem : Fin.last n ∉ Finset.univ.map Fin.castSuccEmb := by
      simp only [Finset.mem_map, Finset.mem_univ, Fin.coe_castSuccEmb, true_and, not_exists]
      intro j h; have hv := congrArg Fin.val h; simp at hv; omega
    have hih : (Finset.filter ((fun i : Fin (n + 1) ↦ (i.val : ZMod 2) = 0) ∘ Fin.castSuccEmb)
        Finset.univ).card = (n + 1) / 2 := by convert ih; simp
    rw [huniv, Finset.filter_insert]
    split_ifs with hlast
    · rw [Finset.card_insert_of_notMem (fun hm ↦ hnotmem (Finset.mem_of_mem_filter _ hm)),
        Finset.filter_map, Finset.card_map, hih]
      simp only [Fin.val_last, zmod_two_natCast_eq_zero_iff] at hlast; omega
    · rw [Finset.filter_map, Finset.card_map, hih]
      simp only [Fin.val_last, zmod_two_natCast_eq_zero_iff] at hlast; omega

private lemma card_fin_filter_Ico {n l r : ℕ} (hlr : l ≤ r) (hrn : r ≤ n) :
    (Finset.univ.filter (fun i : Fin n ↦ l ≤ i.val ∧ i.val < r)).card = r - l := by
  rw [← Fintype.card_fin (r - l), ← Finset.card_univ]
  refine Finset.card_bij (fun (i : Fin n) hi ↦ (⟨i.val - l, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; omega⟩ : Fin (r - l)))
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
  · intro i₁ hi₁ i₂ hi₂ h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
    have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega)
  · intro j _; have hj := j.isLt
    exact ⟨⟨l + j.val, by omega⟩,
      by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega, by ext; simp⟩

private lemma card_fin_filter_shift_pred {n a k : ℕ} (hak : a + k ≤ n)
    (P : ℕ → Prop) [DecidablePred P] :
    (Finset.univ.filter (fun i : Fin n ↦ a ≤ i.val ∧ i.val < a + k ∧ P (i.val - a))).card =
      (Finset.univ.filter (fun j : Fin k ↦ P j.val)).card := by
  refine Finset.card_bij (fun (i : Fin n) hi ↦ (⟨i.val - a, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; omega⟩ : Fin k))
    (fun i hi ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi.2.2)
    ?_ ?_
  · intro i₁ hi₁ i₂ hi₂ h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
    have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega)
  · intro j hj; have hjlt := j.isLt
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact ⟨⟨a + j.val, by omega⟩, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨by omega, by omega, by simpa [Nat.add_sub_cancel_left] using hj⟩, by ext; simp⟩

private lemma card_fin_filter_shift_mod_two {n a k : ℕ} (hak : a + k ≤ n) :
    (Finset.univ.filter (fun i : Fin n ↦
      a ≤ i.val ∧ i.val < a + k ∧ ((i.val - a : ℕ) : ZMod 2) = 0)).card = (k + 1) / 2 := by
  rw [card_fin_filter_shift_pred hak (fun x ↦ (x : ZMod 2) = 0), card_fin_filter_natCast_eq_zero]

private lemma card_fin_filter_shift_succ_mod_two {n a k : ℕ} (hak : a + k ≤ n) :
    (Finset.univ.filter (fun i : Fin n ↦
      a ≤ i.val ∧ i.val < a + k ∧ ((i.val - a + 1 : ℕ) : ZMod 2) = 0)).card = k / 2 := by
  rw [card_fin_filter_shift_pred hak (fun x ↦ ((x + 1 : ℕ) : ZMod 2) = 0)]
  have heq_not : Finset.univ.filter (fun j : Fin k ↦ ((j.val + 1 : ℕ) : ZMod 2) = 0) =
      Finset.univ.filter (fun j : Fin k ↦ ¬ (j.val : ZMod 2) = 0) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, zmod_two_natCast_eq_zero_iff]
    omega
  have hcomp : (Finset.univ.filter (fun j : Fin k ↦ ((j.val + 1 : ℕ) : ZMod 2) = 0)).card +
      (Finset.univ.filter (fun j : Fin k ↦ (j.val : ZMod 2) = 0)).card = k := by
    rw [heq_not, add_comm, Finset.card_filter_add_card_filter_not, Finset.card_univ,
      Fintype.card_fin]
  have h0 := card_fin_filter_natCast_eq_zero k; omega

private lemma parityEvenVertexCount_piecewise {n a L : ℕ} (haL : a + L ≤ n)
    (P : ℕ → ZMod 2) :
    parityEvenVertexCount (fun i : Fin n ↦
      if i.val < a then 0 else if i.val < a + L then P (i.val - a) else 1) =
    a + (Finset.univ.filter (fun i : Fin n ↦
      a ≤ i.val ∧ i.val < a + L ∧ P (i.val - a) = 0)).card := by
  classical
  change (Finset.univ.filter (fun i : Fin n ↦
    (if i.val < a then 0 else if i.val < a + L then P (i.val - a) else 1) = 0)).card = _
  have hsplit : Finset.univ.filter (fun i : Fin n ↦
        (if i.val < a then 0 else if i.val < a + L then P (i.val - a) else 1) = 0) =
      Finset.univ.filter (fun i : Fin n ↦ 0 ≤ i.val ∧ i.val < a) ∪
        Finset.univ.filter (fun i : Fin n ↦ a ≤ i.val ∧ i.val < a + L ∧ P (i.val - a) = 0) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and, zero_le]
    split_ifs with h1 h2
    · exact ⟨fun _ ↦ Or.inl h1, fun _ ↦ rfl⟩
    · exact ⟨fun h ↦ Or.inr ⟨by omega, h2, h⟩,
        fun h ↦ h.elim (fun hlt ↦ absurd hlt h1) (fun h' ↦ h'.2.2)⟩
    · exact ⟨fun h ↦ absurd h one_ne_zero,
        fun h ↦ h.elim (fun hlt ↦ absurd hlt h1) (fun h' ↦ absurd h'.2.1 h2)⟩
  have hdisj : Disjoint (Finset.univ.filter (fun i : Fin n ↦ 0 ≤ i.val ∧ i.val < a))
      (Finset.univ.filter (fun i : Fin n ↦ a ≤ i.val ∧ i.val < a + L ∧ P (i.val - a) = 0)) := by
    rw [Finset.disjoint_left]; intro i hi1 hi2; simp only [Finset.mem_filter] at hi1 hi2; omega
  rw [hsplit, Finset.card_union_of_disjoint hdisj, card_fin_filter_Ico (Nat.zero_le a) (by omega)]
  omega

private lemma parityEdgeImbalance_eq_zero_of_no_adj {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hempty : ∀ u v, ¬ G.Adj u v) (c : V → ZMod 2) :
    parityEdgeImbalance G c = 0 := by
  classical
  have hcard : ∀ b : ZMod 2,
      (Finset.filter (fun e ↦ parityEdgeVal c e = b) G.edgeFinset).card = 0 := by
    intro b; refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr ?_)
    intro e he; induction e using Sym2.ind with
    | _ u v => rw [mem_edgeFinset, mem_edgeSet] at he; exact absurd he (hempty u v)
  change ((Finset.filter (fun e ↦ parityEdgeVal c e = 0) G.edgeFinset).card : ℤ) -
    ((Finset.filter (fun e ↦ parityEdgeVal c e = 1) G.edgeFinset).card : ℤ) = 0
  convert congrArg₂ (fun x y : ℕ ↦ (x : ℤ) - (y : ℤ)) (hcard 0) (hcard 1); simp

/-! ### Path graphs $P_n$ (Theorem 2.1) -/

private def pathEdgeEmb (m : ℕ) : Fin m ↪ Sym2 (Fin (m + 1)) where
  toFun i := s(i.castSucc, i.succ)
  inj' i j h := by
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact Fin.castSucc_inj.mp h1
    · have hv1 := congrArg Fin.val h1; have hv2 := congrArg Fin.val h2
      simp only [Fin.val_castSucc, Fin.val_succ] at hv1 hv2; omega

private lemma pathGraph_edgeFinset_eq (m : ℕ) [DecidableRel (pathGraph (m + 1)).Adj] :
    (pathGraph (m + 1)).edgeFinset = Finset.univ.map (pathEdgeEmb m) := by
  ext e; induction e using Sym2.ind with
  | _ u v =>
    rw [mem_edgeFinset, Finset.mem_map]
    change (pathGraph (m + 1)).Adj u v ↔
      ∃ i ∈ (Finset.univ : Finset (Fin m)), s(i.castSucc, i.succ) = s(u, v)
    rw [pathGraph_adj]
    simp only [Finset.mem_univ, true_and, Sym2.eq_iff, Fin.ext_iff, Fin.val_castSucc,
      Fin.val_succ]
    exact ⟨fun h ↦ h.elim (fun h1 ↦ ⟨⟨u.val, by omega⟩, Or.inl ⟨rfl, h1⟩⟩)
        (fun h1 ↦ ⟨⟨v.val, by omega⟩, Or.inr ⟨rfl, h1⟩⟩),
      fun ⟨i, h1⟩ ↦ h1.elim (fun h ↦ Or.inl (by omega)) (fun h ↦ Or.inr (by omega))⟩

private lemma graphEdgeCount_eq_card {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : graphEdgeCount G = G.edgeFinset.card := by
  obtain ⟨inst, h⟩ : ∃ inst : Fintype G.edgeSet,
      graphEdgeCount G = (@SimpleGraph.edgeFinset V G inst).card := ⟨_, rfl⟩
  rw [h]; congr 2; exact Subsingleton.elim _ _

private lemma parityOddEdgeCount_eq_card {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (c : V → ZMod 2) :
    parityOddEdgeCount G c = (G.edgeFinset.filter (fun e ↦ parityEdgeVal c e = 1)).card := by
  obtain ⟨inst, h⟩ : ∃ inst : Fintype G.edgeSet, parityOddEdgeCount G c =
      ((@SimpleGraph.edgeFinset V G inst).filter (fun e ↦ parityEdgeVal c e = 1)).card := ⟨_, rfl⟩
  rw [h]; congr 3; exact Subsingleton.elim _ _

/-- The path graph `SimpleGraph.pathGraph n` has `n - 1` edges. -/
theorem graphEdgeCount_pathGraph (n : ℕ) : graphEdgeCount (SimpleGraph.pathGraph n) = n - 1 := by
  classical
  cases n with
  | zero =>
    rw [graphEdgeCount_eq_card]
    have hempty : (pathGraph 0).edgeFinset = ∅ := by
      ext e; induction e using Sym2.ind with | _ u _ => exact u.elim0
    rw [hempty]; simp
  | succ m =>
    rw [graphEdgeCount_eq_card, pathGraph_edgeFinset_eq m, Finset.card_map, Finset.card_univ,
      Fintype.card_fin]
    omega

private lemma parityOddEdgeCount_pathGraph (m : ℕ) (c : Fin (m + 1) → ZMod 2) :
    parityOddEdgeCount (pathGraph (m + 1)) c =
      (Finset.univ.filter (fun i : Fin m ↦ c i.castSucc + c i.succ = 1)).card := by
  classical
  rw [parityOddEdgeCount_eq_card, pathGraph_edgeFinset_eq m, Finset.filter_map, Finset.card_map]
  rfl

private def pathOddEdgeColoring (n a m : ℕ) (i : Fin n) : ZMod 2 :=
  if i.val < a then 0
  else if i.val < a + (2 * m + 1) then ((i.val - a : ℕ) : ZMod 2)
  else 1

private lemma parityEvenVertexCount_pathOddEdgeColoring {n a m : ℕ}
    (ham : a + (2 * m + 1) ≤ n) :
    parityEvenVertexCount (pathOddEdgeColoring n a m) = a + m + 1 := by
  rw [show pathOddEdgeColoring n a m =
      (fun i : Fin n ↦ if i.val < a then 0
        else if i.val < a + (2 * m + 1) then ((i.val - a : ℕ) : ZMod 2) else 1) from rfl,
    parityEvenVertexCount_piecewise ham (fun x ↦ (x : ZMod 2)),
    card_fin_filter_shift_mod_two ham]
  omega

private lemma pathOddEdgeColoring_step_eq_one {n a m : ℕ} (i : ℕ) (hi : i + 1 < n) :
    pathOddEdgeColoring n a m ⟨i, by omega⟩ + pathOddEdgeColoring n a m ⟨i + 1, hi⟩ = 1 ↔
      a ≤ i ∧ i < a + (2 * m + 1) := by
  dsimp only [pathOddEdgeColoring]
  by_cases h1 : i < a
  · rcases eq_or_lt_of_le (show i + 1 ≤ a by omega) with h2eq | h2lt
    · simp only [h1, h2eq, lt_self_iff_false, show a < a + (2 * m + 1) by omega, ↓reduceIte,
        Nat.sub_self, Nat.cast_zero, add_zero, zero_ne_one, false_iff, not_and]; omega
    · simp only [h1, h2lt, ↓reduceIte, add_zero, zero_ne_one, false_iff, not_and]; omega
  · have h2 : ¬ i + 1 < a := by omega
    by_cases h3 : i + 1 < a + (2 * m + 1)
    · have h1' : i < a + (2 * m + 1) := by omega
      simp only [h1, h1', h2, h3, ↓reduceIte]
      rw [show ((i + 1 - a : ℕ) : ZMod 2) = ((i - a : ℕ) : ZMod 2) + 1 by
        rw [show i + 1 - a = (i - a) + 1 by omega, Nat.cast_add, Nat.cast_one],
        ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
      simp only [true_iff]; exact ⟨by omega, trivial⟩
    · by_cases h4 : i < a + (2 * m + 1)
      · simp only [h1, h4, h2, h3, ↓reduceIte, show i - a = 2 * m by omega, Nat.cast_mul,
          Nat.cast_ofNat, CharTwo.two_eq_zero, zero_mul, zero_add, true_iff]
        exact ⟨by omega, trivial⟩
      · simp only [h1, h4, h2, h3, ↓reduceIte, zmod_two_one_add_one, zero_ne_one,
          false_iff, not_and]
        intro _ hlt; omega

private lemma parityOddEdgeCount_pathOddEdgeColoring {k a m : ℕ}
    (ham : a + (2 * m + 1) ≤ k) :
    parityOddEdgeCount (pathGraph (k + 1)) (pathOddEdgeColoring (k + 1) a m) = 2 * m + 1 := by
  rw [parityOddEdgeCount_pathGraph]
  have hfilt :
      Finset.univ.filter (fun i : Fin k ↦
        pathOddEdgeColoring (k + 1) a m i.castSucc +
          pathOddEdgeColoring (k + 1) a m i.succ = 1) =
      Finset.univ.filter (fun i : Fin k ↦ a ≤ i.val ∧ i.val < a + (2 * m + 1)) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact pathOddEdgeColoring_step_eq_one i.val (by omega)
  rw [hfilt, card_fin_filter_Ico (by omega) ham]; omega

private def pathEvenEdgeColoring (n a m : ℕ) (i : Fin n) : ZMod 2 :=
  if i.val < a + 1 then 0
  else if i.val < a + 2 * m + 2 then ((i.val - (a + 1) + 1 : ℕ) : ZMod 2)
  else if i.val + 1 < n then 1
  else 0

private lemma parityEvenVertexCount_pathEvenEdgeColoring {n a m : ℕ}
    (ham : a + 2 * m + 2 < n) :
    parityEvenVertexCount (pathEvenEdgeColoring n a m) = a + m + 2 := by
  classical
  change (Finset.univ.filter (fun i : Fin n ↦ pathEvenEdgeColoring n a m i = 0)).card = a + m + 2
  have hsplit :
      Finset.univ.filter (fun i : Fin n ↦ pathEvenEdgeColoring n a m i = 0) =
        (Finset.univ.filter (fun i : Fin n ↦ 0 ≤ i.val ∧ i.val < a + 1) ∪
          Finset.univ.filter (fun i : Fin n ↦ i.val = n - 1)) ∪
        Finset.univ.filter (fun i : Fin n ↦
          a + 1 ≤ i.val ∧ i.val < a + 2 * m + 2 ∧
            ((i.val - (a + 1) + 1 : ℕ) : ZMod 2) = 0) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and, zero_le]
    dsimp only [pathEvenEdgeColoring]; have hi := i.isLt
    split_ifs with h1 h2 h3
    · exact ⟨fun _ ↦ Or.inl (Or.inl h1), fun _ ↦ rfl⟩
    · exact ⟨fun h ↦ Or.inr ⟨by omega, h2, h⟩,
        fun h ↦ h.elim (fun h' ↦ h'.elim (fun hlt ↦ absurd hlt h1) (fun heq ↦ by omega))
          (fun h' ↦ h'.2.2)⟩
    · exact ⟨fun h ↦ absurd h one_ne_zero,
        fun h ↦ h.elim (fun h' ↦ h'.elim (fun hlt ↦ absurd hlt h1) (fun heq ↦ by omega))
          (fun h' ↦ absurd h'.2.1 h2)⟩
    · exact ⟨fun _ ↦ Or.inl (Or.inr (by omega)), fun _ ↦ rfl⟩
  have hdisj1 : Disjoint
      (Finset.univ.filter (fun i : Fin n ↦ 0 ≤ i.val ∧ i.val < a + 1))
      (Finset.univ.filter (fun i : Fin n ↦ i.val = n - 1)) := by
    rw [Finset.disjoint_left]; intro i hi1 hi2; simp only [Finset.mem_filter] at hi1 hi2; omega
  have hdisj2 : Disjoint
      (Finset.univ.filter (fun i : Fin n ↦ 0 ≤ i.val ∧ i.val < a + 1) ∪
        Finset.univ.filter (fun i : Fin n ↦ i.val = n - 1))
      (Finset.univ.filter (fun i : Fin n ↦
        a + 1 ≤ i.val ∧ i.val < a + 2 * m + 2 ∧
          ((i.val - (a + 1) + 1 : ℕ) : ZMod 2) = 0)) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2; simp only [Finset.mem_union, Finset.mem_filter] at hi1 hi2; omega
  have hc2 : (Finset.univ.filter (fun i : Fin n ↦ i.val = n - 1)).card = 1 := by
    have heq : Finset.univ.filter (fun i : Fin n ↦ i.val = n - 1) = {⟨n - 1, by omega⟩} := by
      ext i; simp [Fin.ext_iff]
    rw [heq, Finset.card_singleton]
  have hshift :=
    card_fin_filter_shift_succ_mod_two (n := n) (a := a + 1) (k := 2 * m + 1) (by omega)
  rw [show a + 1 + (2 * m + 1) = a + 2 * m + 2 by omega] at hshift
  rw [hsplit, Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
    card_fin_filter_Ico (Nat.zero_le _) (by omega), hc2, hshift]
  omega

private lemma pathEvenEdgeColoring_step_eq_one {n a m : ℕ}
    (ham : a + 2 * m + 2 < n) (i : ℕ) (hi : i + 1 < n) :
    pathEvenEdgeColoring n a m ⟨i, by omega⟩ + pathEvenEdgeColoring n a m ⟨i + 1, hi⟩ = 1 ↔
      (a ≤ i ∧ i < a + 2 * m + 1) ∨ i + 2 = n := by
  dsimp only [pathEvenEdgeColoring]
  by_cases h1 : i < a
  · simp only [show i < a + 1 by omega, show i + 1 < a + 1 by omega, ↓reduceIte,
      add_zero, zero_ne_one, false_iff]; omega
  · by_cases h2 : i = a
    · simp only [show i < a + 1 by omega, show ¬ i + 1 < a + 1 by omega,
        show i + 1 < a + 2 * m + 2 by omega, show i + 1 - (a + 1) + 1 = 1 by omega,
        ↓reduceIte, Nat.cast_one, zero_add, true_iff]; exact Or.inl ⟨by omega, by omega⟩
    · have h1a : ¬ i < a + 1 := by omega
      have h1b : ¬ i + 1 < a + 1 := by omega
      by_cases h3 : i + 1 < a + 2 * m + 2
      · have h3' : i < a + 2 * m + 2 := by omega
        simp only [h1a, h1b, h3', h3, ↓reduceIte]
        rw [show ((i + 1 - (a + 1) + 1 : ℕ) : ZMod 2) = ((i - (a + 1) + 1 : ℕ) : ZMod 2) + 1 by
          rw [show i + 1 - (a + 1) + 1 = (i - (a + 1) + 1) + 1 by omega, Nat.cast_add,
            Nat.cast_one], ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
        simp only [true_iff]; exact Or.inl ⟨by omega, by omega⟩
      · have hval_i : (if i < a + 2 * m + 2 then ((i - (a + 1) + 1 : ℕ) : ZMod 2)
            else if i + 1 < n then 1 else 0) = 1 := by
          split_ifs with h4
          · rw [zmod_two_natCast_eq_one_iff]; omega
          · rfl
        rw [ite_eq_right (fun h ↦ absurd h h1a), ite_eq_right (fun h ↦ absurd h h1b),
          hval_i, ite_eq_right (fun h ↦ absurd h h3)]
        by_cases hlast : i + 2 < n
        · simp only [hlast, ↓reduceIte, zmod_two_one_add_one, zero_ne_one, false_iff,
            not_or, not_and]; exact ⟨fun _ _ ↦ by omega, fun h ↦ by omega⟩
        · simp only [hlast, ↓reduceIte, add_zero, true_iff]; exact Or.inr (by omega)

private lemma parityOddEdgeCount_pathEvenEdgeColoring {k a m : ℕ}
    (ham : a + 2 * m + 2 < k + 1) :
    parityOddEdgeCount (pathGraph (k + 1)) (pathEvenEdgeColoring (k + 1) a m) = 2 * m + 2 := by
  rw [parityOddEdgeCount_pathGraph]
  have hfilt : Finset.univ.filter (fun i : Fin k ↦
        pathEvenEdgeColoring (k + 1) a m i.castSucc +
          pathEvenEdgeColoring (k + 1) a m i.succ = 1) =
      insert ⟨k - 1, by omega⟩
        (Finset.univ.filter (fun i : Fin k ↦ a ≤ i.val ∧ i.val < a + 2 * m + 1)) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_univ, true_and, Fin.ext_iff]
    change pathEvenEdgeColoring (k + 1) a m ⟨i.val, by omega⟩ +
      pathEvenEdgeColoring (k + 1) a m ⟨i.val + 1, by omega⟩ = 1 ↔ _
    rw [pathEvenEdgeColoring_step_eq_one ham i.val (by omega)]
    have hi := i.isLt; omega
  have hnotmem : (⟨k - 1, by omega⟩ : Fin k) ∉
      Finset.univ.filter (fun i : Fin k ↦ a ≤ i.val ∧ i.val < a + 2 * m + 1) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  rw [hfilt, Finset.card_insert_of_notMem hnotmem, card_fin_filter_Ico (by omega) (by omega)]; omega

private lemma parityOddVertexCount_le_of_even_eq {n : ℕ} (c : Fin n → ZMod 2)
    (heq : parityEvenVertexCount c = evenPerrinCount n) :
    parityOddVertexCount c ≤ oddPerrinCount n := by
  have htot := parityEvenVertexCount_add_parityOddVertexCount c
  have hsum := evenPerrinCount_add_oddPerrinCount n
  rw [Fintype.card_fin] at htot; omega

/-- Every path graph `SimpleGraph.pathGraph n` admits a Perrin cordial labeling
(`arXiv:2511.00575`, Theorem 2.1). -/
theorem isPerrinCordial_pathGraph (n : ℕ) : IsPerrinCordial (SimpleGraph.pathGraph n) := by
  classical
  rw [isPerrinCordial_iff_exists_parity, Fintype.card_fin]
  by_cases hn1 : n ≤ 1
  · refine ⟨fun _ ↦ 0, ?_, ?_, ?_⟩
    · have h : parityEvenVertexCount (fun _ : Fin n ↦ (0 : ZMod 2)) = n := by
        change (Finset.univ.filter (fun _ : Fin n ↦ (0 : ZMod 2) = 0)).card = n; simp
      rw [h]; interval_cases n; · exact Nat.zero_le _
      · exact one_le_evenPerrinCount 1
    · have h : parityOddVertexCount (fun _ : Fin n ↦ (0 : ZMod 2)) = 0 := by
        change (Finset.univ.filter (fun _ : Fin n ↦ (0 : ZMod 2) = 1)).card = 0; simp
      rw [h]; exact Nat.zero_le _
    · rw [parityEdgeImbalance_eq_zero_of_no_adj _ (fun u v h ↦ by
        rw [pathGraph_adj] at h; have := u.isLt; have := v.isLt; omega)]; simp
  by_cases hn3 : n ≤ 3
  · have hev := parityEvenVertexCount_pathOddEdgeColoring (n := n) (a := n - 2) (m := 0) (by omega)
    have hodd : parityOddVertexCount (pathOddEdgeColoring n (n - 2) 0) = 1 := by
      have htot := parityEvenVertexCount_add_parityOddVertexCount (pathOddEdgeColoring n (n - 2) 0)
      rw [Fintype.card_fin] at htot; omega
    have hodd_e : parityOddEdgeCount (pathGraph n) (pathOddEdgeColoring n (n - 2) 0) = 1 := by
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      have h1 := parityOddEdgeCount_pathOddEdgeColoring (k := k) (a := k + 1 - 2) (m := 0)
        (by omega)
      omega
    refine ⟨pathOddEdgeColoring n (n - 2) 0, ?_, ?_, ?_⟩
    · have h2 : evenPerrinCount 2 = 2 := by decide
      have h3 : evenPerrinCount 3 = 3 := by decide
      interval_cases n <;> omega
    · rw [hodd]; exact one_le_oddPerrinCount (by omega)
    · rw [parityEdgeImbalance_eq_sub_two_mul, graphEdgeCount_pathGraph, hodd_e, abs_le]; omega
  obtain ⟨hev_lo, hev_hi⟩ := evenPerrinCount_bounds n
  obtain ⟨hdiv7_lo, hdiv7_hi⟩ := div_pos_bounds n 7 (by omega)
  obtain ⟨hdiv4_lo, hdiv4_hi⟩ := div_pos_bounds n 4 (by omega)
  by_cases hmod4 : n % 4 = 1
  · obtain ⟨t, ht1, ht_eq⟩ : ∃ t, 1 ≤ t ∧ n = 4 * t + 1 := ⟨n / 4, by omega, by omega⟩
    let a := evenPerrinCount n - (t + 1)
    have ha_bounds : t + 1 ≤ evenPerrinCount n ∧ evenPerrinCount n ≤ 3 * t + 1 := by
      by_cases hle13 : n ≤ 13
      · obtain ⟨h1, h2⟩ := (evenPerrinCount_small_range (by omega) hle13).2.2.1 hmod4; omega
      · omega
    have ham : a + 2 * (t - 1) + 2 < n := by omega
    have hev := parityEvenVertexCount_pathEvenEdgeColoring ham
    have hodd_e : parityOddEdgeCount (pathGraph n) (pathEvenEdgeColoring n a (t - 1)) = 2 * t := by
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      have h1 := parityOddEdgeCount_pathEvenEdgeColoring (k := k) (a := a) (m := t - 1) ham; omega
    refine ⟨pathEvenEdgeColoring n a (t - 1), by omega,
      parityOddVertexCount_le_of_even_eq _ (by omega), ?_⟩
    rw [parityEdgeImbalance_eq_sub_two_mul, graphEdgeCount_pathGraph, hodd_e, abs_le]; omega
  · obtain ⟨m, hm_lo, hm_hi⟩ : ∃ m, n ≤ 4 * m + 4 ∧ 4 * m + 2 ≤ n := by
      refine ⟨(n - 2) / 4, ?_⟩; obtain ⟨h1, h2⟩ := div_pos_bounds (n - 2) 4 (by omega); omega
    have hm_bounds : m + 1 ≤ evenPerrinCount n ∧ evenPerrinCount n + m < n := by
      by_cases hle13 : n ≤ 13
      · obtain ⟨h1, h2, _, _⟩ := evenPerrinCount_small_range (by omega) hle13; omega
      · omega
    let a := evenPerrinCount n - (m + 1)
    have ham : a + (2 * m + 1) < n := by omega
    have hev := parityEvenVertexCount_pathOddEdgeColoring (n := n) (a := a) (m := m) (by omega)
    have hodd_e : parityOddEdgeCount (pathGraph n) (pathOddEdgeColoring n a m) = 2 * m + 1 := by
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      have h1 := parityOddEdgeCount_pathOddEdgeColoring (k := k) (a := a) (m := m) (by omega); omega
    refine ⟨pathOddEdgeColoring n a m, by omega,
      parityOddVertexCount_le_of_even_eq _ (by omega), ?_⟩
    rw [parityEdgeImbalance_eq_sub_two_mul, graphEdgeCount_pathGraph, hodd_e, abs_le]; omega

/-! ### Cycle graphs $C_n$ (Lemma 2.2 and Theorem 2.3) -/

private def cycleEdgeEmb (n : ℕ) (hn : 3 ≤ n) : Fin n ↪ Sym2 (Fin n) :=
  let one : Fin n := ⟨1, by omega⟩
  { toFun := fun i ↦ s(i, i + one)
    inj' := fun i j h ↦ by
      rw [Sym2.eq_iff] at h
      rcases h with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact h1
      · exfalso; have hi := i.isLt; have hj := j.isLt
        have hv1 : i.val = (j.val + 1) % n := congrArg Fin.val h1
        have hv2 : (i.val + 1) % n = j.val := congrArg Fin.val h2
        have hmod : ∀ x < n, (x + 1) % n = if x + 1 < n then x + 1 else 0 := fun x hx ↦ by
          split_ifs with hlt; · exact Nat.mod_eq_of_lt hlt
          · rw [show x + 1 = n by omega, Nat.mod_self]
        rw [hmod j.val hj] at hv1; rw [hmod i.val hi] at hv2; split_ifs at hv1 hv2 <;> omega }

private lemma cycleGraph_edgeFinset_eq {n : ℕ} (hn : 3 ≤ n) [DecidableRel (cycleGraph n).Adj] :
    (cycleGraph n).edgeFinset = Finset.univ.map (cycleEdgeEmb n hn) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  have hone : (⟨1, by omega⟩ : Fin (k + 3)) = 1 := Fin.ext (Nat.mod_eq_of_lt (by omega)).symm
  ext e; induction e using Sym2.ind with
  | _ u v =>
    rw [mem_edgeFinset, mem_edgeSet, Finset.mem_map]
    change (cycleGraph (k + 3)).Adj u v ↔
      ∃ i ∈ (Finset.univ : Finset (Fin (k + 3))), s(i, i + ⟨1, by omega⟩) = s(u, v)
    rw [hone, show (cycleGraph (k + 3)).Adj u v ↔ u - v = 1 ∨ v - u = 1 from Iff.rfl]
    simp only [Finset.mem_univ, true_and, Sym2.eq_iff]
    exact ⟨fun h ↦ h.elim (fun h1 ↦ ⟨v, Or.inr ⟨rfl, (sub_eq_iff_eq_add'.mp h1).symm⟩⟩)
        (fun h1 ↦ ⟨u, Or.inl ⟨rfl, (sub_eq_iff_eq_add'.mp h1).symm⟩⟩),
      fun ⟨i, h1⟩ ↦ h1.elim (fun ⟨h1, h2⟩ ↦ Or.inr (h1 ▸ h2 ▸ add_sub_cancel_left i 1))
        (fun ⟨h1, h2⟩ ↦ Or.inl (h1 ▸ h2 ▸ add_sub_cancel_left i 1))⟩

/-- For `n ≥ 3`, the cycle graph `SimpleGraph.cycleGraph n` has `n` edges. -/
theorem graphEdgeCount_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    graphEdgeCount (SimpleGraph.cycleGraph n) = n := by
  classical
  rw [graphEdgeCount_eq_card, cycleGraph_edgeFinset_eq hn, Finset.card_map, Finset.card_univ,
    Fintype.card_fin]

private lemma parityOddEdgeCount_cycleGraph {n : ℕ} (hn : 3 ≤ n) (c : Fin n → ZMod 2) :
    parityOddEdgeCount (cycleGraph n) c =
      (Finset.univ.filter (fun i : Fin n ↦ c i + c (i + ⟨1, by omega⟩) = 1)).card := by
  classical
  rw [parityOddEdgeCount_eq_card, cycleGraph_edgeFinset_eq hn, Finset.filter_map, Finset.card_map]
  rfl

/-- On any cycle graph `SimpleGraph.cycleGraph n` (`n ≥ 3`), every `ZMod 2` vertex parity
assignment induces an even number of odd edges. -/
theorem even_parityOddEdgeCount_cycleGraph {n : ℕ} (hn : 3 ≤ n) (c : Fin n → ZMod 2) :
    Even (parityOddEdgeCount (SimpleGraph.cycleGraph n) c) := by
  have : NeZero n := ⟨by omega⟩; let one : Fin n := ⟨1, by omega⟩
  rw [parityOddEdgeCount_cycleGraph hn, even_iff_two_dvd, ← ZMod.natCast_eq_zero_iff]
  have hsum_zero : (∑ i : Fin n, (c i + c (i + one))) = 0 := by
    rw [Finset.sum_add_distrib]
    change (∑ i : Fin n, c i) + ∑ i : Fin n, c ((Equiv.addRight one) i) = 0
    rw [Equiv.sum_comp (Equiv.addRight one) c, CharTwo.add_self_eq_zero]
  have hterm : ∀ i : Fin n,
      c i + c (i + one) = if c i + c (i + one) = 1 then (1 : ZMod 2) else 0 := fun i ↦ by
    have hv : (c i + c (i + one)).val < 2 := ZMod.val_lt _
    split_ifs with h1; · exact h1
    · rw [← (ZMod.val_injective 2).eq_iff] at h1 ⊢
      change (c i + c (i + one)).val ≠ 1 at h1; change (c i + c (i + one)).val = 0; omega
  have hsum_card : (∑ i : Fin n, (c i + c (i + one))) =
      ((Finset.univ.filter (fun i : Fin n ↦ c i + c (i + one) = 1)).card : ZMod 2) := by
    rw [Finset.sum_congr rfl (fun i _ ↦ hterm i), ← Finset.sum_filter, Finset.sum_const,
      nsmul_eq_mul, mul_one]
  exact hsum_card.symm.trans hsum_zero

/-- No injective labeling of `SimpleGraph.cycleGraph (2 * m)` whose edge imbalance satisfies
`ε ≡ 2 (mod 4)` can be Perrin cordial (`arXiv:2511.00575`, Lemma 2.2). -/
theorem not_isPerrinCordialLabeling_cycleGraph_two_mul_of_modEq_four (m : ℕ)
    (ι : Fin (2 * m) ↪ Fin (Fintype.card (Fin (2 * m)) + 1))
    (hmod : edgeImbalance (SimpleGraph.cycleGraph (2 * m)) ι % 4 = 2) :
    ¬ IsPerrinCordialLabeling (SimpleGraph.cycleGraph (2 * m)) ι := by
  change ¬ |edgeImbalance (SimpleGraph.cycleGraph (2 * m)) ι| ≤ 1
  rw [abs_le]; omega

/-- If `SimpleGraph.cycleGraph (2 * m)` admits an injective labeling `ι` with edge imbalance
`ε ≡ 2 (mod 4)`, then `SimpleGraph.cycleGraph (2 * m)` is not Perrin cordial
(`arXiv:2511.00575v1`, Lemma 2.2). -/
theorem not_isPerrinCordial_cycleGraph_two_mul_of_modEq_four (m : ℕ)
    (ι : Fin (2 * m) ↪ Fin (Fintype.card (Fin (2 * m)) + 1))
    (hmod : edgeImbalance (SimpleGraph.cycleGraph (2 * m)) ι % 4 = 2) :
    ¬ IsPerrinCordial (SimpleGraph.cycleGraph (2 * m)) := by
  let c : Fin (2 * m) → ZMod 2 := fun v ↦ perrinParity (ι v)
  have himb_eq : edgeImbalance (cycleGraph (2 * m)) ι =
    parityEdgeImbalance (cycleGraph (2 * m)) c :=
    rfl
  by_cases hm2 : m < 2
  · interval_cases m
    · rw [himb_eq, parityEdgeImbalance_eq_zero_of_no_adj _ (fun u _ _ ↦ u.elim0)] at hmod
      omega
    · have hedge : graphEdgeCount (cycleGraph (2 * 1)) = 1 := by
        classical
        rw [graphEdgeCount_eq_card]
        have heq : (cycleGraph (2 * 1)).edgeFinset = {s((0 : Fin (2 * 1)), 1)} := by
          ext e; induction e using Sym2.ind with
          | _ u v =>
            rw [mem_edgeFinset, mem_edgeSet, Finset.mem_singleton]
            fin_cases u <;> fin_cases v <;> decide
        rw [heq, Finset.card_singleton]
      have hsum := parityEvenEdgeCount_add_parityOddEdgeCount (cycleGraph (2 * 1)) c
      rw [himb_eq, parityEdgeImbalance_eq_sub_two_mul, hedge] at hmod
      omega
  · have hn : 3 ≤ 2 * m := by omega
    rw [himb_eq, parityEdgeImbalance_eq_sub_two_mul, graphEdgeCount_cycleGraph hn] at hmod
    rcases even_parityOddEdgeCount_cycleGraph hn c with ⟨k, hk⟩
    intro hcord
    rw [isPerrinCordial_iff_exists_parity] at hcord
    rcases hcord with ⟨c', _, _, himb⟩
    rw [parityEdgeImbalance_eq_sub_two_mul, graphEdgeCount_cycleGraph hn] at himb
    rcases even_parityOddEdgeCount_cycleGraph hn c' with ⟨k', hk'⟩
    rw [abs_le] at himb
    omega

/-- Non-vacuity witness for `not_isPerrinCordial_cycleGraph_two_mul_of_modEq_four`: `C_6` admits
an injective labeling with edge imbalance congruent to `2 (mod 4)`. -/
theorem exists_cycleGraph_six_edgeImbalance_modEq_four :
    ∃ ι : Fin (2 * 3) ↪ Fin (Fintype.card (Fin (2 * 3)) + 1),
      edgeImbalance (SimpleGraph.cycleGraph (2 * 3)) ι % 4 = 2 := by
  let ι : Fin (2 * 3) ↪ Fin (Fintype.card (Fin (2 * 3)) + 1) := Fin.castLEEmb (by simp)
  refine ⟨ι, ?_⟩
  change parityEdgeImbalance (cycleGraph (2 * 3)) (fun v ↦ perrinParity (ι v)) % 4 = 2
  rw [parityEdgeImbalance_eq_sub_two_mul, graphEdgeCount_cycleGraph (by omega)]
  rcases even_parityOddEdgeCount_cycleGraph (by omega) (fun v ↦ perrinParity (ι v)) with ⟨k, hk⟩
  omega

private def cycleRunAlternating (n a t : ℕ) (i : Fin n) : ZMod 2 :=
  if i.val < a then 0
  else if i.val < a + 2 * t then ((i.val - a + 1 : ℕ) : ZMod 2)
  else 1

private lemma parityEvenVertexCount_cycleRunAlternating {n a t : ℕ} (hat : a + 2 * t ≤ n) :
    parityEvenVertexCount (cycleRunAlternating n a t) = a + t := by
  have h := parityEvenVertexCount_piecewise (n := n) hat (fun x ↦ ((x + 1 : ℕ) : ZMod 2))
  rw [card_fin_filter_shift_succ_mod_two hat] at h; exact h.trans (by omega)

private lemma cycleRunAlternating_step_eq_one {n a t : ℕ}
    (hn : 3 ≤ n) (ha : 1 ≤ a) (ht : 1 ≤ t) (hat : a + 2 * t ≤ n) (i : Fin n) :
    cycleRunAlternating n a t i + cycleRunAlternating n a t (i + ⟨1, by omega⟩) = 1 ↔
      (a ≤ i.val + 1 ∧ i.val + 1 < a + 2 * t) ∨
        (a + 2 * t < n ∧ (i.val + 1 = a + 2 * t ∨ i.val = n - 1)) := by
  have hi := i.isLt
  have hstep_val : (i + ⟨1, by omega⟩).val = if i.val + 1 < n then i.val + 1 else 0 := by
    change (i.val + 1) % n = if i.val + 1 < n then i.val + 1 else 0
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · rw [show i.val + 1 = n by omega, Nat.mod_self]
  dsimp only [cycleRunAlternating]; rw [hstep_val]
  by_cases h1 : i.val + 1 < a
  · simp only [show i.val < a by omega, show i.val + 1 < n by omega, h1, ↓reduceIte,
      add_zero, zero_ne_one, false_iff]; omega
  · by_cases h2 : i.val + 1 = a
    · simp only [show i.val < a by omega, show i.val + 1 < n by omega,
        show ¬ i.val + 1 < a by omega, show i.val + 1 < a + 2 * t by omega,
        show i.val + 1 - a + 1 = 1 by omega, ↓reduceIte, Nat.cast_one, zero_add, true_iff]
      exact Or.inl ⟨by omega, trivial⟩
    · have h3a : ¬ i.val < a := by omega
      by_cases h3 : i.val + 1 < a + 2 * t
      · simp only [h3a, show i.val < a + 2 * t by omega, show i.val + 1 < n by omega,
          show ¬ i.val + 1 < a by omega, h3, ↓reduceIte]
        rw [show ((i.val + 1 - a + 1 : ℕ) : ZMod 2) = ((i.val - a + 1 : ℕ) : ZMod 2) + 1 by
          rw [show i.val + 1 - a + 1 = (i.val - a + 1) + 1 by omega, Nat.cast_add, Nat.cast_one],
          ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
        simp only [true_iff]; exact Or.inl ⟨by omega, trivial⟩
      · by_cases h4 : i.val + 1 = a + 2 * t
        · have h4b : i.val < a + 2 * t := by omega
          have h4c : i.val - a + 1 = 2 * t := by omega
          have h4d : ((2 * t : ℕ) : ZMod 2) = 0 := by rw [zmod_two_natCast_eq_zero_iff]; omega
          by_cases hfull : a + 2 * t = n
          · simp only [h3a, h4b, show ¬ i.val + 1 < n by omega, show (0 : ℕ) < a by omega,
              ↓reduceIte, h4c, h4d, add_zero, zero_ne_one, false_iff]; omega
          · simp only [h3a, h4b, show i.val + 1 < n by omega, show ¬ i.val + 1 < a by omega,
              show ¬ i.val + 1 < a + 2 * t by omega, ↓reduceIte, h4c, h4d, zero_add, true_iff]
            exact Or.inr ⟨by omega, Or.inl h4⟩
        · have h5b : ¬ i.val < a + 2 * t := by omega
          by_cases hlast : i.val + 1 < n
          · simp only [h3a, h5b, hlast, show ¬ i.val + 1 < a by omega,
              show ¬ i.val + 1 < a + 2 * t by omega, ↓reduceIte, zmod_two_one_add_one,
              zero_ne_one, false_iff, not_or, not_and]; exact ⟨fun _ _ ↦ by omega, by omega⟩
          · simp only [h3a, h5b, hlast, show (0 : ℕ) < a by omega, ↓reduceIte, add_zero, true_iff]
            exact Or.inr ⟨by omega, Or.inr (by omega)⟩

private lemma parityOddEdgeCount_cycleRunAlternating {n a t : ℕ}
    (hn : 3 ≤ n) (ha : 1 ≤ a) (ht : 1 ≤ t) (hat : a + 2 * t ≤ n) :
    parityOddEdgeCount (cycleGraph n) (cycleRunAlternating n a t) =
      2 * t + (if a + 2 * t = n then 0 else 2) := by
  rw [parityOddEdgeCount_cycleGraph hn]
  split_ifs with hfull
  · have hfilt : Finset.univ.filter (fun i : Fin n ↦
          cycleRunAlternating n a t i + cycleRunAlternating n a t (i + ⟨1, by omega⟩) = 1) =
        Finset.univ.filter (fun i : Fin n ↦ a - 1 ≤ i.val ∧ i.val < a - 1 + 2 * t) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [cycleRunAlternating_step_eq_one hn ha ht hat i]; omega
    rw [hfilt, card_fin_filter_Ico (by omega) (by omega)]; omega
  · have hfilt : Finset.univ.filter (fun i : Fin n ↦
          cycleRunAlternating n a t i + cycleRunAlternating n a t (i + ⟨1, by omega⟩) = 1) =
        insert ⟨n - 1, by omega⟩ (insert ⟨a + 2 * t - 1, by omega⟩
          (Finset.univ.filter (fun i : Fin n ↦ a - 1 ≤ i.val ∧ i.val < a - 1 + 2 * t))) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_univ, true_and,
        Fin.ext_iff]; rw [cycleRunAlternating_step_eq_one hn ha ht hat i]; omega
    have hnot1 : (⟨a + 2 * t - 1, by omega⟩ : Fin n) ∉
        Finset.univ.filter (fun i : Fin n ↦ a - 1 ≤ i.val ∧ i.val < a - 1 + 2 * t) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    have hnot2 : (⟨n - 1, by omega⟩ : Fin n) ∉ insert ⟨a + 2 * t - 1, by omega⟩
        (Finset.univ.filter (fun i : Fin n ↦ a - 1 ≤ i.val ∧ i.val < a - 1 + 2 * t)) := by
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff]
      omega
    rw [hfilt, Finset.card_insert_of_notMem hnot2, Finset.card_insert_of_notMem hnot1,
      card_fin_filter_Ico (by omega) (by omega)]; omega

/-- For `n ≥ 3`, the cycle graph `SimpleGraph.cycleGraph n` is Perrin cordial if and only if
`n % 4 ≠ 2` (`arXiv:2511.00575`, Theorem 2.3). -/
theorem isPerrinCordial_cycleGraph_iff {n : ℕ} (hn : 3 ≤ n) :
    IsPerrinCordial (SimpleGraph.cycleGraph n) ↔ n % 4 ≠ 2 := by
  constructor
  · intro hcord hmod2
    rw [isPerrinCordial_iff_exists_parity] at hcord
    rcases hcord with ⟨c, _, _, himb⟩
    rw [parityEdgeImbalance_eq_sub_two_mul, graphEdgeCount_cycleGraph hn] at himb
    rcases even_parityOddEdgeCount_cycleGraph hn c with ⟨k, hk⟩; rw [abs_le] at himb; omega
  · intro hne2
    rw [isPerrinCordial_iff_exists_parity, Fintype.card_fin]
    obtain ⟨hdiv7_lo, hdiv7_hi⟩ := div_pos_bounds n 7 (by omega)
    obtain ⟨hdiv4_lo, hdiv4_hi⟩ := div_pos_bounds n 4 (by omega)
    obtain ⟨s, hs_ge, h2s_le, hsmall_s, hlarge_s, himb_bound⟩ :
        ∃ s, 1 ≤ s ∧ 2 * s ≤ n ∧ (n ≤ 5 → s = 1) ∧
          (7 ≤ n → 2 ≤ s ∧ 4 * s ≤ n + 1 ∧ n ≤ 4 * s + 1) ∧
          |(n : ℤ) - 2 * ((2 * s : ℕ) : ℤ)| ≤ 1 := by
      refine ⟨if n % 4 = 3 then n / 4 + 1 else n / 4, ?_⟩
      split_ifs <;> refine ⟨by omega, by omega, fun _ ↦ by omega,
        fun _ ↦ ⟨by omega, by omega, by omega⟩, by rw [abs_le]; omega⟩
    obtain ⟨hev_lo, hev_hi⟩ := evenPerrinCount_bounds n
    by_cases hn5 : n ≤ 5
    · have hs1 : s = 1 := hsmall_s hn5
      have hev := parityEvenVertexCount_cycleRunAlternating (n := n) (a := n - 2) (t := 1)
        (by omega)
      have hev_le : parityEvenVertexCount (cycleRunAlternating n (n - 2) 1) ≤
          evenPerrinCount n := by
        have h3 : evenPerrinCount 3 = 3 := by decide
        have h4 : evenPerrinCount 4 = 3 := by decide
        have h5 : evenPerrinCount 5 = 4 := by decide
        interval_cases n <;> omega
      have hodd : parityOddVertexCount (cycleRunAlternating n (n - 2) 1) ≤ oddPerrinCount n := by
        have htot :=
          parityEvenVertexCount_add_parityOddVertexCount (cycleRunAlternating n (n - 2) 1)
        have hodd1 : 1 ≤ oddPerrinCount n := one_le_oddPerrinCount (by omega)
        have hsum := evenPerrinCount_add_oddPerrinCount n
        rw [Fintype.card_fin] at htot; omega
      have hodd_e :
          parityOddEdgeCount (cycleGraph n) (cycleRunAlternating n (n - 2) 1) = 2 * s := by
        have h1 := parityOddEdgeCount_cycleRunAlternating (n := n) (a := n - 2) (t := 1)
          hn (by omega) (by omega) (by omega)
        have hfull : n - 2 + 2 * 1 = n := by omega
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hfull h)] at h1; omega
      refine ⟨cycleRunAlternating n (n - 2) 1, hev_le, hodd, ?_⟩
      rw [parityEdgeImbalance_eq_sub_two_mul, graphEdgeCount_cycleGraph hn, hodd_e]
      exact himb_bound
    · obtain ⟨hs2, hs_hi, hs_lo⟩ := hlarge_s (by omega)
      have hev_range : s ≤ evenPerrinCount n ∧ evenPerrinCount n + s ≤ n := by
        by_cases hle13 : n ≤ 13
        · obtain ⟨_, _, _, h7⟩ := evenPerrinCount_small_range (by omega) hle13
          obtain ⟨h7a, h7b⟩ := h7 (by omega); omega
        · omega
      let a := evenPerrinCount n - (s - 1); let t := s - 1
      have hev := parityEvenVertexCount_cycleRunAlternating (n := n) (a := a) (t := t) (by omega)
      have hodd_e : parityOddEdgeCount (cycleGraph n) (cycleRunAlternating n a t) = 2 * s := by
        have h1 := parityOddEdgeCount_cycleRunAlternating (n := n) (a := a) (t := t)
          hn (by omega) (by omega) (by omega)
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))] at h1; omega
      refine ⟨cycleRunAlternating n a t, by omega, parityOddVertexCount_le_of_even_eq _ (by omega),
        (by rw [parityEdgeImbalance_eq_sub_two_mul, graphEdgeCount_cycleGraph hn, hodd_e];
            exact himb_bound)⟩

end Papers.arxiv_2511_00575
