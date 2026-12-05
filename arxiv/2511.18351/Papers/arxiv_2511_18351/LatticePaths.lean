module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Voalaza Mahavily Romuald Aubert, Benjamin
   Randrianirina, "Explicit Formulas and Combinatorial Interpretation of Triangular Arrays",
   arXiv:2511.18351, https://arxiv.org/abs/2511.18351. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_18351.Defs
public import Mathlib.Data.Finset.Powerset

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring

/-!
# Triangular Recurrence Arrays via Weighted E/NE Lattice Paths

Formalization of Sections 1 and 2 (through Application 1, lines 192--502) of Aubert and
Randrianirina, *Explicit Formulas and Combinatorial Interpretation of Triangular Arrays*
(`arXiv:2511.18351`), reusing canonical `PaperLib` carriers (`nonnegLatticePathSet`,
`degenerateDescFactorial`, and `Combinatorics.generalizedStirling`).
-/

public section

namespace Papers.arxiv_2511_18351

open Finset

/-! ### 1. Triangular Recurrence Uniqueness and GKP Arrays -/

section TriangularRecurrence

variable {R : Type*} [Semiring R]

/-- Equivalence between `IsTriangularRec` and `1 ≤ n` / `1 ≤ k` subtraction indexing. -/
theorem isTriangularRec_iff_nat_sub (a b T : ℕ → ℕ → R) :
    IsTriangularRec a b T ↔
      IsTriangularInit T ∧ (∀ n, 1 ≤ n → T n 0 = a n 0 * T (n - 1) 0) ∧
        (∀ n k, 1 ≤ n → 1 ≤ k → T n k = a n k * T (n - 1) k + b n k * T (n - 1) (k - 1)) := by
  rw [IsTriangularRec_def]
  refine and_congr_right fun _ ↦ and_congr
    ⟨fun h n hn ↦ by obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; simpa using h m,
      fun h n ↦ by simpa using h (n + 1) (Nat.succ_pos n)⟩
    ⟨fun h n k hn hk ↦ by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk; simpa using h m j,
      fun h n k ↦ by simpa using h (n + 1) (k + 1) (Nat.succ_pos n) (Nat.succ_pos k)⟩

end TriangularRecurrence

/-! ### 2. Weighted E/NE Lattice Paths and `Lemma \ref{rem2}` -/

section WeightedLatticePaths

private theorem en_map_fst_sum {P : List (ℤ × ℤ)} (hP : ∀ s ∈ P, s = (1, 0) ∨ s = (1, 1)) :
    (P.map Prod.fst).sum = (P.length : ℤ) := by
  induction P with
  | nil => simp
  | cons s P ih => rcases hP s List.mem_cons_self with rfl | rfl <;>
      simp [ih fun t ht ↦ hP t (List.mem_cons_of_mem _ ht), add_comm]

private theorem en_map_snd_sum {P : List (ℤ × ℤ)} (hP : ∀ s ∈ P, s = (1, 0) ∨ s = (1, 1)) :
    (P.map Prod.snd).sum = (P.count (1, 1) : ℤ) := by
  induction P with
  | nil => simp
  | cons s P ih =>
    have ih' := ih fun t ht ↦ hP t (List.mem_cons_of_mem _ ht)
    rcases hP s List.mem_cons_self with rfl | rfl
    · simp [List.count_cons_of_ne (by decide : ((1 : ℤ), (0 : ℤ)) ≠ (1, 1)), ih']
    · simp [List.count_cons_self, ih', add_comm]

private theorem mem_enPathFinset_iff_steps (n k : ℕ) (P : List (ℤ × ℤ)) :
    P ∈ enPathFinset n k ↔
      (∀ s ∈ P, s = (1, 0) ∨ s = (1, 1)) ∧ P.length = n ∧ P.count (1, 1) = k := by
  rw [mem_enPathFinset_iff, Combinatorics.isNonnegLatticePath_iff]
  constructor
  · rintro ⟨hmem, hend, _⟩
    have hmem' : ∀ s ∈ P, s = (1, 0) ∨ s = (1, 1) :=
      fun s hs ↦ (mem_enStepSet_iff s).mp (hmem s hs)
    rw [Combinatorics.pathEnd_eq_sum, zero_add, zero_add, en_map_fst_sum hmem',
      en_map_snd_sum hmem'] at hend
    exact ⟨hmem', Int.ofNat.inj (congrArg Prod.fst hend), Int.ofNat.inj (congrArg Prod.snd hend)⟩
  · rintro ⟨hmem', hlen, hcnt⟩
    refine ⟨fun s hs ↦ (mem_enStepSet_iff s).mpr (hmem' s hs), ?_, fun Q hQ ↦ ?_⟩
    · rw [Combinatorics.pathEnd_eq_sum, zero_add, zero_add, en_map_fst_sum hmem',
        en_map_snd_sum hmem', hlen, hcnt]
    · rw [Combinatorics.pathEnd_eq_sum, zero_add,
        en_map_snd_sum fun s hs ↦ hmem' s (hQ.mem hs)]
      exact Int.natCast_nonneg _

/-- `enPathFinset n k` is empty whenever `n < k`. -/
theorem enPathFinset_eq_empty_of_lt {n k : ℕ} (h : n < k) : enPathFinset n k = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro P hP; obtain ⟨_, hlen, hcnt⟩ := (mem_enPathFinset_iff_steps n k P).mp hP
  have hle : P.count (1, 1) ≤ P.length := List.count_le_length; omega

private theorem prod_fin_cast {R : Type*} [CommMonoid R] {m n : ℕ} (h : m = n)
    (f : Fin m → R) (g : Fin n → R)
    (hfg : ∀ i : Fin n, f ⟨i.1, Nat.lt_of_lt_of_eq i.2 h.symm⟩ = g i) :
    (∏ i : Fin m, f i) = ∏ i : Fin n, g i := by
  subst h; exact Finset.prod_congr rfl fun i _ ↦ hfg i

private theorem enPathWeight_snoc {R : Type*} [CommSemiring R] (a b : ℕ → ℕ → R)
    {n k : ℕ} {P : List (ℤ × ℤ)} (hP : P ∈ enPathFinset n k) (step : ℤ × ℤ) :
    enPathWeight a b (P ++ [step]) =
      (if step.2 = 1 then b (n + 1) (k + 1) else a (n + 1) k) * enPathWeight a b P := by
  obtain ⟨hmem, hlen, hcnt⟩ := (mem_enPathFinset_iff_steps n k P).mp hP
  have hlen' : (P ++ [step]).length = n + 1 := by simp [hlen]
  rw [enPathWeight_def, prod_fin_cast hlen' _ (fun i : Fin (n + 1) ↦
    if (P ++ [step])[i.1].2 = 1 then b (i.1 + 1) (enPathHeight (P ++ [step]) i.1 + 1)
    else a (i.1 + 1) (enPathHeight (P ++ [step]) i.1)) (fun _ ↦ rfl),
    Fin.prod_univ_castSucc, mul_comm, enPathWeight_def]
  refine congrArg₂ (· * ·) ?_ (symm <| prod_fin_cast hlen _ _ fun i ↦ ?_)
  · have hht : enPathHeight (P ++ [step]) n = k := by
      rw [enPathHeight_def, List.take_left' hlen, en_map_snd_sum hmem, hcnt]; rfl
    simp [Fin.val_last, List.getElem_append_right hlen.le, hlen, hht]
  · have hi_lt : i.1 < P.length := Nat.lt_of_lt_of_eq i.2 hlen.symm
    have hht : enPathHeight (P ++ [step]) i.1 = enPathHeight P i.1 := by
      rw [enPathHeight_def, List.take_append_of_le_length (Nat.le_of_lt hi_lt), enPathHeight_def]
    simp [Fin.val_castSucc, List.getElem_append_left hi_lt, hht]

private theorem list_eq_take_append_getElem {α : Type*} {l : List α} {n : ℕ}
    (hl : l.length = n + 1) : l = l.take n ++ [l[n]'(by omega)] := by
  refine List.ext_getElem (by simp [hl]) fun i hi _ ↦ ?_
  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp (hl ▸ hi)) with hlt | rfl
  · rw [List.getElem_append_left (by simp [hl]; omega), List.getElem_take]
  · rw [List.getElem_append_right (by simp [hl])]; simp [hl]

private theorem enPathFinset_snoc {n k k' : ℕ} {P : List (ℤ × ℤ)}
    (hP : P ∈ enPathFinset n k) {s : ℤ × ℤ} (hs : s = (1, 0) ∨ s = (1, 1))
    (hk' : k' = if s = (1, 1) then k + 1 else k) : P ++ [s] ∈ enPathFinset (n + 1) k' := by
  obtain ⟨hmem, hlen, hcnt⟩ := (mem_enPathFinset_iff_steps n k P).mp hP
  refine (mem_enPathFinset_iff_steps (n + 1) k' _).mpr ⟨fun t ht ↦ ?_, by simp [hlen], ?_⟩
  · rcases List.mem_append.mp ht with ht | ht
    · exact hmem t ht
    · rw [List.mem_singleton.mp ht]; exact hs
  · rw [List.count_append, hcnt, hk']; rcases hs with rfl | rfl <;> rfl

private theorem enPathFinset_take_last {n k : ℕ} {P : List (ℤ × ℤ)}
    (hP : P ∈ enPathFinset (n + 1) k) :
    ∃ hlen : P.length = n + 1,
      (P[n]'(by omega) = (1, 0) ∧ P.take n ∈ enPathFinset n k) ∨
      (P[n]'(by omega) = (1, 1) ∧ 1 ≤ k ∧ P.take n ∈ enPathFinset n (k - 1)) := by
  obtain ⟨hmem, hlen, hcnt⟩ := (mem_enPathFinset_iff_steps (n + 1) k P).mp hP
  have hcnt' := hcnt
  conv_lhs at hcnt' => rw [list_eq_take_append_getElem hlen]
  rw [List.count_append] at hcnt'
  have hsub : ∀ s ∈ P.take n, s = (1, 0) ∨ s = (1, 1) :=
    fun s hs ↦ hmem s (List.take_subset n P hs)
  rcases hmem (P[n]'(by omega)) (List.getElem_mem _) with hlast | hlast
  · have h0 : ([((1 : ℤ), (0 : ℤ))]).count (1, 1) = 0 := rfl
    rw [hlast, h0] at hcnt'
    exact ⟨hlen, Or.inl ⟨hlast,
      (mem_enPathFinset_iff_steps n k _).mpr ⟨hsub, by simp [hlen], by omega⟩⟩⟩
  · have h1 : ([((1 : ℤ), (1 : ℤ))]).count (1, 1) = 1 := rfl
    rw [hlast, h1] at hcnt'
    exact ⟨hlen, Or.inr ⟨hlast, by omega,
      (mem_enPathFinset_iff_steps n (k - 1) _).mpr ⟨hsub, by simp [hlen], by omega⟩⟩⟩

/-- Recurrence `\eqref{relprinc}` for `enTotalPathWeight` at `k = 0`. -/
theorem enTotalPathWeight_succ_zero {R : Type*} [CommSemiring R] (a b : ℕ → ℕ → R) (n : ℕ) :
    enTotalPathWeight a b (n + 1) 0 = a (n + 1) 0 * enTotalPathWeight a b n 0 := by
  rw [enTotalPathWeight_def, enTotalPathWeight_def, Finset.mul_sum]
  refine symm <| Finset.sum_bij (fun P _ ↦ P ++ [(1, 0)])
    (fun _ hP ↦ enPathFinset_snoc hP (Or.inl rfl) rfl) (fun _ _ _ _ h ↦ List.append_cancel_right h)
    (fun P hP ↦ ?_) (fun P hP ↦ by rw [enPathWeight_snoc a b hP]; simp)
  obtain ⟨hlen, ⟨h0, ht⟩ | ⟨_, hlt, _⟩⟩ := enPathFinset_take_last hP
  · exact ⟨P.take n, ht, by rw [← h0, ← list_eq_take_append_getElem hlen]⟩
  · omega

/-- Recurrence `\eqref{relprinc}` for `enTotalPathWeight` at `(n + 1, k + 1)`. -/
theorem enTotalPathWeight_succ_succ {R : Type*} [CommSemiring R] (a b : ℕ → ℕ → R) (n k : ℕ) :
    enTotalPathWeight a b (n + 1) (k + 1) =
      a (n + 1) (k + 1) * enTotalPathWeight a b n (k + 1) +
        b (n + 1) (k + 1) * enTotalPathWeight a b n k := by
  rw [enTotalPathWeight_def, ← Finset.sum_filter_add_sum_filter_not
      (enPathFinset (n + 1) (k + 1)) (fun P ↦ P.getLast? = some (1, 0)),
    enTotalPathWeight_def, enTotalPathWeight_def, Finset.mul_sum, Finset.mul_sum]
  refine congrArg₂ (· + ·)
    (symm <| Finset.sum_bij (fun P _ ↦ P ++ [(1, 0)])
      (fun _ hP ↦ Finset.mem_filter.mpr ⟨enPathFinset_snoc hP (Or.inl rfl) rfl, by simp⟩)
      (fun _ _ _ _ h ↦ List.append_cancel_right h) (fun P hP ↦ ?_)
      (fun P hP ↦ by rw [enPathWeight_snoc a b hP]; simp))
    (symm <| Finset.sum_bij (fun P _ ↦ P ++ [(1, 1)])
      (fun _ hP ↦ Finset.mem_filter.mpr ⟨enPathFinset_snoc hP (Or.inr rfl) rfl, by simp⟩)
      (fun _ _ _ _ h ↦ List.append_cancel_right h) (fun P hP ↦ ?_)
      (fun P hP ↦ by rw [enPathWeight_snoc a b hP]; simp))
  · rcases Finset.mem_filter.mp hP with ⟨hP', hlast⟩
    obtain ⟨hlen, ⟨h0, ht⟩ | ⟨h1, _, _⟩⟩ := enPathFinset_take_last hP'
    · exact ⟨P.take n, ht, by rw [← h0, ← list_eq_take_append_getElem hlen]⟩
    · have hl := (congrArg List.getLast? (list_eq_take_append_getElem hlen)).trans
        List.getLast?_concat
      simp [hl, h1] at hlast
  · rcases Finset.mem_filter.mp hP with ⟨hP', hlast⟩
    obtain ⟨hlen, ⟨h0, _⟩ | ⟨h1, _, ht⟩⟩ := enPathFinset_take_last hP'
    · have hl := (congrArg List.getLast? (list_eq_take_append_getElem hlen)).trans
        List.getLast?_concat
      simp [hl, h0] at hlast
    · exact ⟨P.take n, ht, by rw [← h1, ← list_eq_take_append_getElem hlen]⟩

/-- `enTotalPathWeight a b` satisfies `IsTriangularRec a b` (`Lemma \ref{rem2}`). -/
theorem enTotalPathWeight_isTriangularRec {R : Type*} [CommSemiring R] (a b : ℕ → ℕ → R) :
    IsTriangularRec a b (enTotalPathWeight a b) := by
  refine ⟨⟨?_, ?_⟩, enTotalPathWeight_succ_zero a b, enTotalPathWeight_succ_succ a b⟩
  · have h00 : enPathFinset 0 0 = {[]} := by
      ext P; rw [mem_enPathFinset_iff_steps, Finset.mem_singleton]
      exact ⟨fun ⟨_, hlen, _⟩ ↦ List.length_eq_zero_iff.mp hlen, fun h ↦ by subst h; simp⟩
    rw [enTotalPathWeight_def, h00, Finset.sum_singleton, enPathWeight_nil]
  · intro n k hlt; rw [enTotalPathWeight_def, enPathFinset_eq_empty_of_lt hlt, Finset.sum_empty]

/-- Total E/NE path weight agrees with `triangularArray` everywhere (`Lemma \ref{rem2}`). -/
theorem enTotalPathWeight_eq_triangularArray {R : Type*} [CommSemiring R] (a b : ℕ → ℕ → R)
    (n k : ℕ) : enTotalPathWeight a b n k = triangularArray a b n k :=
  eq_triangularArray_of_rec (enTotalPathWeight_isTriangularRec a b) n k

/-- Converse (`Lemma \ref{rem2}`): any array satisfying `IsTriangularRec a b` equals
`enTotalPathWeight a b`. -/
theorem eq_enTotalPathWeight_of_rec {R : Type*} [CommSemiring R] {a b T : ℕ → ℕ → R}
    (hT : IsTriangularRec a b T) (n k : ℕ) : T n k = enTotalPathWeight a b n k := by
  rw [eq_triangularArray_of_rec hT n k, enTotalPathWeight_eq_triangularArray]

end WeightedLatticePaths

/-! ### 3. Example & Figure `\ref{saryresauex}` and Increasing Sequences -/

section ExampleAndIncreasingSeq

/-- Example lattice path from `(0, 0)` to `(6, 3)` (`Figure \ref{saryresauex}`):
`E, NE, NE, E, NE, E`. -/
@[expose] def figSaryresauexPath : List (ℤ × ℤ) :=
  [(1, 0), (1, 1), (1, 1), (1, 0), (1, 1), (1, 0)]

theorem figSaryresauexPath_def :
    figSaryresauexPath = [(1, 0), (1, 1), (1, 1), (1, 0), (1, 1), (1, 0)] := rfl

/-- `figSaryresauexPath` belongs to `enPathFinset 6 3`. -/
theorem figSaryresauexPath_mem : figSaryresauexPath ∈ enPathFinset 6 3 := by
  rw [mem_enPathFinset_iff_steps, figSaryresauexPath_def]; exact ⟨by decide, rfl, rfl⟩

/-- Exact step-weight evaluation of `figSaryresauexPath`:
$a_{1,0} b_{2,1} b_{3,2} a_{4,2} b_{5,3} a_{6,3}$. -/
theorem enPathWeight_figSaryresauexPath {R : Type*} [CommSemiring R] (a b : ℕ → ℕ → R) :
    enPathWeight a b figSaryresauexPath = a 1 0 * b 2 1 * b 3 2 * a 4 2 * b 5 3 * a 6 3 := by
  rw [enPathWeight_def, figSaryresauexPath_def]
  change (∏ i : Fin 6, _) = _
  rw [Fin.prod_univ_six]; simp [enPathHeight_def, mul_assoc]

/-- Canonical equivalence between `IncreasingSeq k n` and `k`-element subsets of `Fin n`. -/
@[expose] def increasingSeqEquivPowersetCard (k n : ℕ) :
    IncreasingSeq k n ≃ Finset.powersetCard k (Finset.univ : Finset (Fin n)) where
  toFun σ :=
    ⟨Finset.image σ.1 Finset.univ, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
      rw [Finset.card_image_of_injective _ σ.2.injective, Finset.card_fin]⟩⟩
  invFun s :=
    let emb := s.1.orderEmbOfFin (Finset.mem_powersetCard.mp s.2).2
    ⟨emb, emb.strictMono⟩
  left_inv σ := by
    ext1
    have hcard : (Finset.image σ.1 Finset.univ).card = k := by
      rw [Finset.card_image_of_injective _ σ.2.injective, Finset.card_fin]
    exact (Finset.orderEmbOfFin_unique hcard
      (fun x ↦ Finset.mem_image_of_mem _ (Finset.mem_univ x)) σ.2).symm
  right_inv s := by ext x; simp

@[simp]
theorem coe_increasingSeqEquivPowersetCard_apply (k n : ℕ) (σ : IncreasingSeq k n) :
    (increasingSeqEquivPowersetCard k n σ).1 = Finset.image σ.1 Finset.univ := rfl

/-- Exact cardinality of `IncreasingSeq k n` is `n.choose k`. -/
theorem card_increasingSeq (k n : ℕ) : Fintype.card (IncreasingSeq k n) = n.choose k := by
  rw [Fintype.card_congr (increasingSeqEquivPowersetCard k n), Fintype.card_coe,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private theorem list_count_ofFn {α : Type*} [DecidableEq α] {n : ℕ} (f : Fin n → α) (a : α) :
    (List.ofFn f).count a = ∑ i : Fin n, if f i = a then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.count_cons, ih, Fin.sum_univ_succ, Nat.add_comm]
    congr 1; by_cases h : f 0 = a <;> simp [h]

private theorem count_take_eq_card_filter {P : List (ℤ × ℤ)}
    (hP : ∀ s ∈ P, s = (1, 0) ∨ s = (1, 1)) {m n : ℕ} (hlen : P.length = n) (hm : m ≤ n) :
    (P.take m).count (1, 1) = (Finset.univ.filter fun j : Fin n ↦
      j.1 < m ∧ (P[j.1]'(Nat.lt_of_lt_of_eq j.2 hlen.symm)).2 = 1).card := by
  subst hlen
  rw [← List.ofFn_getElem (xs := P.take m), list_count_ofFn, ← Finset.card_filter]
  have hlen' : (P.take m).length = m := List.length_take_of_le hm
  refine Finset.card_bij (fun (j : Fin (P.take m).length) _ ↦
      ⟨j.1, lt_of_lt_of_le (Nat.lt_of_lt_of_eq j.2 hlen') hm⟩)
    (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h)) (fun j hj ↦ ?_)
  · have hj' := (Finset.mem_filter.mp hj).2
    rcases hP ((P.take m)[j.1]) (List.take_subset m P (List.getElem_mem _)) with h0 | h1
    · simp [h0] at hj'
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_of_lt_of_eq j.2 hlen',
        by simpa [List.getElem_take] using congrArg Prod.snd h1⟩
  · rcases Finset.mem_filter.mp hj with ⟨_, hjm, h1⟩
    refine ⟨⟨j.1, Nat.lt_of_lt_of_eq hjm hlen'.symm⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.ext rfl⟩
    rcases hP P[j.1] (List.getElem_mem _) with h0 | h1'
    · simp [h0] at h1
    · simp [List.getElem_take, h1']

private noncomputable def enPathFinsetEquivPowersetCard (n k : ℕ) :
    ↥(enPathFinset n k) ≃ Finset.powersetCard k (Finset.univ : Finset (Fin n)) where
  toFun P :=
    have hP := (mem_enPathFinset_iff_steps n k P.1).mp P.2
    ⟨Finset.univ.filter fun i : Fin n ↦ (P.1[i.1]'(Nat.lt_of_lt_of_eq i.2 hP.2.1.symm)).2 = 1,
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
        have hcnt := count_take_eq_card_filter hP.1 hP.2.1 le_rfl
        rw [List.take_of_length_le hP.2.1.le] at hcnt
        exact (congrArg Finset.card (by ext j; simp)).trans (hcnt.symm.trans hP.2.2)⟩⟩
  invFun s :=
    ⟨List.ofFn fun i : Fin n ↦ if i ∈ s.1 then ((1 : ℤ), (1 : ℤ)) else (1, 0), by
      rw [mem_enPathFinset_iff_steps]
      refine ⟨fun x hx ↦ ?_, List.length_ofFn, ?_⟩
      · obtain ⟨i, _, rfl⟩ := List.mem_ofFn.mp hx; split_ifs <;> simp
      · rw [list_count_ofFn, ← Finset.card_filter]
        exact (congrArg Finset.card (by ext i; by_cases hi : i ∈ s.1 <;> simp [hi])).trans
          (Finset.mem_powersetCard.mp s.2).2⟩
  left_inv P := by
    ext1; obtain ⟨hmem, hlen, _⟩ := (mem_enPathFinset_iff_steps n k P.1).mp P.2
    refine List.ext_getElem (by simp [hlen]) fun i hi _ ↦ ?_
    have hi' : i < n := by simpa using hi
    simp only [List.getElem_ofFn, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hmem (P.1[i]'(Nat.lt_of_lt_of_eq hi' hlen.symm)) (List.getElem_mem _) with h0 | h1 <;>
      [simp [h0]; simp [h1]]
  right_inv s := by
    ext i; simp only [List.getElem_ofFn, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hi : i ∈ s.1 <;> simp [hi]

/-- Canonical bijection between `enPathFinset n k` and `IncreasingSeq k n`. -/
noncomputable def enPathFinsetEquivIncreasingSeq (n k : ℕ) :
    ↥(enPathFinset n k) ≃ IncreasingSeq k n :=
  (enPathFinsetEquivPowersetCard n k).trans (increasingSeqEquivPowersetCard k n).symm

/-- Exact cardinality of `enPathFinset n k` is `n.choose k`. -/
theorem card_enPathFinset (n k : ℕ) (_hk : k ≤ n) : (enPathFinset n k).card = n.choose k := by
  rw [← Fintype.card_coe, Fintype.card_congr (enPathFinsetEquivIncreasingSeq n k),
    card_increasingSeq]

/-- Complement bijection `IncreasingSeq k n ≃ IncreasingSeq (n - k) n` for `k ≤ n`. -/
@[expose] def increasingSeqComplement {k n : ℕ} (hk : k ≤ n) :
    IncreasingSeq k n ≃ IncreasingSeq (n - k) n :=
  let complEquiv :
      Finset.powersetCard k (Finset.univ : Finset (Fin n)) ≃
        Finset.powersetCard (n - k) (Finset.univ : Finset (Fin n)) :=
    { toFun := fun s ↦ ⟨s.1ᶜ, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
        rw [Finset.card_compl, Fintype.card_fin, (Finset.mem_powersetCard.mp s.2).2]⟩⟩
      invFun := fun s ↦ ⟨s.1ᶜ, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
        rw [Finset.card_compl, Fintype.card_fin, (Finset.mem_powersetCard.mp s.2).2]; omega⟩⟩
      left_inv := fun s ↦ Subtype.ext (compl_compl s.1)
      right_inv := fun s ↦ Subtype.ext (compl_compl s.1) }
  (increasingSeqEquivPowersetCard k n).trans
    (complEquiv.trans (increasingSeqEquivPowersetCard (n - k) n).symm)

private theorem increasingSeqComplement_range {k n : ℕ} (hk : k ≤ n) (σ : IncreasingSeq k n) :
    Finset.image (increasingSeqComplement hk σ).1 Finset.univ =
      (Finset.image σ.1 Finset.univ)ᶜ := by
  simp [increasingSeqComplement, increasingSeqEquivPowersetCard]

private theorem figSaryresauexPath_increasingSeq_eq :
    (enPathFinsetEquivIncreasingSeq 6 3 ⟨figSaryresauexPath, figSaryresauexPath_mem⟩).1 =
      ![1, 2, 4] := by
  have hmem : ∀ x : Fin 3, ![1, 2, 4] x ∈
      (enPathFinsetEquivPowersetCard 6 3 ⟨figSaryresauexPath, figSaryresauexPath_mem⟩).1 := by
    simp only [enPathFinsetEquivPowersetCard, Equiv.coe_fn_mk, figSaryresauexPath_def]; decide
  have hcard : (enPathFinsetEquivPowersetCard 6 3
      ⟨figSaryresauexPath, figSaryresauexPath_mem⟩).1.card = 3 := by
    simp only [enPathFinsetEquivPowersetCard, Equiv.coe_fn_mk, figSaryresauexPath_def]; decide
  exact (Finset.orderEmbOfFin_unique hcard hmem (by decide)).symm

/-- Image of `figSaryresauexPath` in `IncreasingSeq 3 6` corresponds to `(2, 3, 5)` in 1-based
indexing. -/
theorem figSaryresauexPath_increasingSeq_apply :
    (fun i : Fin 3 ↦
      ((enPathFinsetEquivIncreasingSeq 6 3 ⟨figSaryresauexPath, figSaryresauexPath_mem⟩).1 i).1 +
        1) = ![2, 3, 5] := by
  ext i; rw [figSaryresauexPath_increasingSeq_eq]; revert i; decide

/-- Complement of `figSaryresauexPath` in `IncreasingSeq 3 6` corresponds to `(1, 4, 6)` in
1-based indexing. -/
theorem figSaryresauexPath_compl_apply :
    (fun i : Fin 3 ↦ ((increasingSeqComplement (by decide : 3 ≤ 6)
      (enPathFinsetEquivIncreasingSeq 6 3
        ⟨figSaryresauexPath, figSaryresauexPath_mem⟩)).1 i).1 + 1) = ![1, 4, 6] := by
  have heq1 : Finset.image (enPathFinsetEquivIncreasingSeq 6 3
      ⟨figSaryresauexPath, figSaryresauexPath_mem⟩).1 Finset.univ =
      Finset.image (![1, 2, 4] : Fin 3 → Fin 6) Finset.univ :=
    congrArg (Finset.image · Finset.univ) figSaryresauexPath_increasingSeq_eq
  set τ := increasingSeqComplement (by decide : 3 ≤ 6)
    (enPathFinsetEquivIncreasingSeq 6 3 ⟨figSaryresauexPath, figSaryresauexPath_mem⟩)
  have himg : Finset.image τ.1 Finset.univ =
      (Finset.image (![1, 2, 4] : Fin 3 → Fin 6) Finset.univ)ᶜ :=
    (increasingSeqComplement_range (by decide : 3 ≤ 6) _).trans (congrArg (·ᶜ) heq1)
  have heq2 : (![0, 3, 5] : Fin 3 → Fin 6) = τ.1 := by
    have hsm : StrictMono (![0, 3, 5] : Fin 3 → Fin 6) := by decide
    have hcard : (Finset.image τ.1 Finset.univ).card = 6 - 3 := by
      rw [Finset.card_image_of_injective _ τ.2.injective, Finset.card_fin]
    have hemb : τ.1 = (Finset.image τ.1 Finset.univ).orderEmbOfFin hcard :=
      Finset.orderEmbOfFin_unique hcard
        (fun x ↦ Finset.mem_image_of_mem _ (Finset.mem_univ x)) τ.2
    rw [hemb]
    exact Finset.orderEmbOfFin_unique hcard
      (fun x ↦ by rw [himg]; revert x; decide) hsm
  ext i
  rw [← heq2]
  revert i
  decide

end ExampleAndIncreasingSeq

/-! ### 4. General Path-Weight Formulas (`Theorem \ref{princitheo}`--`Corollary \ref{corrnerw}`) -/

section GeneralPathFormulas

private theorem strictMono_fin_le_val {m n : ℕ} {f : Fin m → Fin n} (hf : StrictMono f)
    (i : Fin m) : i.1 ≤ (f i).1 := by
  rcases i with ⟨i, hi⟩
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    have hi' : i < m := Nat.lt_of_succ_lt hi
    have hlt : (f ⟨i, hi'⟩).1 < (f ⟨i + 1, hi⟩).1 :=
      Fin.lt_def.mp (hf (Fin.lt_def.mpr (Nat.lt_succ_self i)))
    have hle := ih hi'; dsimp only at hlt hle ⊢; omega

private theorem enPathHeight_eq_card_filter {n k : ℕ} (P : ↥(enPathFinset n k))
    (hlen : P.1.length = n) {m : ℕ} (hm : m ≤ n) :
    enPathHeight P.1 m = (Finset.univ.filter fun j : Fin n ↦
      j.1 < m ∧ (P.1[j.1]'(Nat.lt_of_lt_of_eq j.2 hlen.symm)).2 = 1).card := by
  have hmem := (mem_enPathFinset_iff_steps n k P.1).mp P.2 |>.1
  rw [enPathHeight_def, en_map_snd_sum (fun s hs ↦ hmem s (List.take_subset m P.1 hs)),
    Int.toNat_natCast, count_take_eq_card_filter hmem hlen hm]

private theorem card_filter_lt_val_fin {k : ℕ} (i : Fin k) :
    (Finset.univ.filter fun r : Fin k ↦ r.1 < i.1).card = i.1 := by
  conv_rhs => rw [← Finset.card_range i.1]
  exact Finset.card_bij (fun (r : Fin k) _ ↦ r.1)
    (fun _ hr ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hr).2) (fun _ _ _ _ h ↦ Fin.ext h)
    (fun r hr ↦ ⟨⟨r, lt_trans (Finset.mem_range.mp hr) i.2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hr⟩, rfl⟩)

private theorem card_image_filter_val_lt_self {m n : ℕ} {f : Fin m → Fin n} (hf : StrictMono f)
    (i : Fin m) :
    ((Finset.image f Finset.univ).filter fun y : Fin n ↦ y.1 < (f i).1).card = i.1 := by
  rw [Finset.filter_image, Finset.card_image_of_injective _ hf.injective]
  have h : (Finset.univ.filter fun r : Fin m ↦ (f r).1 < (f i).1) =
      Finset.univ.filter fun r : Fin m ↦ r.1 < i.1 := by
    ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hf.lt_iff_lt
  rw [h, card_filter_lt_val_fin]

private theorem enPathWeight_eq_increasingSeq_prod {R : Type*} [CommSemiring R] (a b : ℕ → ℕ → R)
    {n k : ℕ} (hk : k ≤ n) (P : ↥(enPathFinset n k)) :
    enPathWeight a b P.1 =
      (∏ i : Fin (n - k),
        a (((increasingSeqComplement hk (enPathFinsetEquivIncreasingSeq n k P)).1 i).1 + 1)
          (((increasingSeqComplement hk
            (enPathFinsetEquivIncreasingSeq n k P)).1 i).1 - i.1)) *
      (∏ i : Fin k, b (((enPathFinsetEquivIncreasingSeq n k P).1 i).1 + 1) (i.1 + 1)) := by
  have hlen := (mem_enPathFinset_iff_steps n k P.1).mp P.2 |>.2.1
  set σ := enPathFinsetEquivIncreasingSeq n k P
  set τ := increasingSeqComplement hk σ
  let S : Finset (Fin n) :=
    Finset.univ.filter fun j : Fin n ↦ (P.1[j.1]'(Nat.lt_of_lt_of_eq j.2 hlen.symm)).2 = 1
  have hS : Finset.image σ.1 Finset.univ = S := by
    simp [σ, enPathFinsetEquivIncreasingSeq, increasingSeqEquivPowersetCard,
      enPathFinsetEquivPowersetCard, S]
  have hT : Finset.image τ.1 Finset.univ = Sᶜ := by rw [increasingSeqComplement_range hk σ, hS]
  have hht : ∀ m ≤ n, enPathHeight P.1 m = (S.filter fun j : Fin n ↦ j.1 < m).card := by
    intro m hm; rw [enPathHeight_eq_card_filter P hlen hm]; congr 1; ext j; simp [S, and_comm]
  rw [enPathWeight_def, prod_fin_cast hlen _ (fun j : Fin n ↦
    if (P.1[j.1]'(Nat.lt_of_lt_of_eq j.2 hlen.symm)).2 = 1 then
      b (j.1 + 1) (enPathHeight P.1 j.1 + 1) else a (j.1 + 1) (enPathHeight P.1 j.1))
    (fun _ ↦ rfl), ← Finset.prod_compl_mul_prod S]
  refine congrArg₂ (· * ·) ?_ ?_
  · rw [← hT, Finset.prod_image (fun _ _ _ _ h ↦ τ.2.injective h)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hmemT : τ.1 i ∈ Sᶜ := by rw [← hT]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
    have hj' : (P.1[(τ.1 i).1]'(Nat.lt_of_lt_of_eq (τ.1 i).2 hlen.symm)).2 ≠ 1 := by
      simpa [S] using hmemT
    have hpart := Finset.card_filter_add_card_filter_not
      (s := Finset.univ.filter fun j : Fin n ↦ j.1 < (τ.1 i).1) (p := (· ∈ S))
    have hS_part : ((Finset.univ.filter fun j : Fin n ↦ j.1 < (τ.1 i).1).filter (· ∈ S)).card =
        enPathHeight P.1 (τ.1 i).1 := by
      rw [hht (τ.1 i).1 (Nat.le_of_lt (τ.1 i).2)]; congr 1; ext j; simp [and_comm]
    have hSc_part : ((Finset.univ.filter fun j : Fin n ↦ j.1 < (τ.1 i).1).filter (· ∉ S)).card =
        i.1 := by
      rw [show ((Finset.univ.filter fun j : Fin n ↦ j.1 < (τ.1 i).1).filter (· ∉ S)) =
          Sᶜ.filter fun j : Fin n ↦ j.1 < (τ.1 i).1 from by ext j; simp [and_comm],
        ← hT, card_image_filter_val_lt_self τ.2 i]
    rw [card_filter_lt_val_fin, hS_part, hSc_part] at hpart
    split_ifs with h
    · exact absurd h hj'
    · rw [show enPathHeight P.1 (τ.1 i).1 = (τ.1 i).1 - i.1 by omega]
  · rw [← hS, Finset.prod_image (fun _ _ _ _ h ↦ σ.2.injective h)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hmemS : σ.1 i ∈ S := by rw [← hS]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
    have hj' : (P.1[(σ.1 i).1]'(Nat.lt_of_lt_of_eq (σ.1 i).2 hlen.symm)).2 = 1 :=
      (Finset.mem_filter.mp hmemS).2
    have hht_i : enPathHeight P.1 (σ.1 i).1 = i.1 := by
      rw [hht (σ.1 i).1 (Nat.le_of_lt (σ.1 i).2), ← hS, card_image_filter_val_lt_self σ.2 i]
    simp only [hj', ↓reduceIte, hht_i]

/-- General path-weight expansion of a triangular recurrence over `IncreasingSeq k n`
(`Theorem \ref{princitheo}`). -/
theorem princitheo {R : Type*} [CommSemiring R] {a b T : ℕ → ℕ → R}
    (hT : IsTriangularRec a b T) {n k : ℕ} (hk : k ≤ n) :
    T n k =
      ∑ σ : IncreasingSeq k n,
        (∏ i : Fin (n - k),
          a (((increasingSeqComplement hk σ).1 i).1 + 1)
            (((increasingSeqComplement hk σ).1 i).1 - i.1)) *
        (∏ i : Fin k, b ((σ.1 i).1 + 1) (i.1 + 1)) := by
  rw [eq_enTotalPathWeight_of_rec hT, enTotalPathWeight_def, ← Finset.sum_coe_sort]
  exact Fintype.sum_equiv (enPathFinsetEquivIncreasingSeq n k) _ _
    fun P ↦ enPathWeight_eq_increasingSeq_prod a b hk P

/-- Explicit formula in the unit-step case `b = 1` with affine `a = a₂ n + a₁ k + a₀`
(`Corollary \ref{cor11}`). -/
theorem cor11 {R : Type*} [CommRing R] {a₂ a₁ a₀ : R} {F : ℕ → ℕ → R}
    (hF : IsTriangularRec (gkpCoeff a₂ a₁ a₀) (fun _ _ ↦ 1) F) {n k : ℕ} (hk : k ≤ n) :
    F n k =
      ∑ p : IncreasingSeq (n - k) n,
        ∏ i : Fin (n - k), ((a₂ + a₁) * ((p.1 i).1 + 1 : R) - a₁ * (i.1 + 1 : R) + a₀) := by
  rw [princitheo hF hk]
  refine Fintype.sum_equiv (increasingSeqComplement hk) _ _ fun σ ↦ ?_
  simp only [Finset.prod_const_one, mul_one]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hle : i.1 ≤ ((increasingSeqComplement hk σ).1 i).1 :=
    strictMono_fin_le_val (increasingSeqComplement hk σ).2 i
  simp only [gkpCoeff_apply, Nat.cast_add, Nat.cast_one, Nat.cast_sub hle]; ring

/-- Multiplicative reduction when `b n k = b₀ + b₁ * k` depends only on height `k`
(`Lemma \ref{cor1}`), expressed via `degenerateDescFactorial`. -/
theorem cor1 {R : Type*} [CommRing R] {a T F : ℕ → ℕ → R} {b₀ b₁ : R}
    (hT : IsTriangularRec a (fun _ k ↦ b₀ + b₁ * (k : R)) T)
    (hF : IsTriangularRec a (fun _ _ ↦ 1) F) (n k : ℕ) :
    T n k = degenerateDescFactorial (-b₁) (b₀ + b₁) k * F n k := by
  rcases Nat.lt_or_ge n k with hlt | hle
  · rw [hT.1.2 n k hlt, hF.1.2 n k hlt, mul_zero]
  · rw [princitheo hT hle, princitheo hF hle, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have hprod : ∏ i : Fin k, (b₀ + b₁ * ((i.1 + 1 : ℕ) : R)) =
        degenerateDescFactorial (-b₁) (b₀ + b₁) k := by
      rw [degenerateDescFactorial_def,
        Fin.prod_univ_eq_prod_range (fun i : ℕ ↦ b₀ + b₁ * ((i + 1 : ℕ) : R)) k]
      exact Finset.prod_congr rfl fun i _ ↦ by push_cast; ring
    rw [hprod]; simp only [Finset.prod_const_one, mul_one]; ring

/-- Specialization of `cor1` at `b₁ = 0`. -/
theorem cor1_b1_zero {R : Type*} [CommRing R] {a T F : ℕ → ℕ → R} {b₀ : R}
    (hT : IsTriangularRec a (fun _ _ ↦ b₀) T)
    (hF : IsTriangularRec a (fun _ _ ↦ 1) F) (n k : ℕ) : T n k = b₀ ^ k * F n k := by
  have hT' : IsTriangularRec a (fun _ k ↦ b₀ + (0 : R) * (k : R)) T := by simpa using hT
  rw [cor1 hT' hF n k, neg_zero, add_zero, degenerateDescFactorial_zero_left]

/-- Specialization of `cor1` at `b₀ = 0`. -/
theorem cor1_b0_zero {R : Type*} [CommRing R] {a T F : ℕ → ℕ → R} {b₁ : R}
    (hT : IsTriangularRec a (fun _ k ↦ b₁ * (k : R)) T)
    (hF : IsTriangularRec a (fun _ _ ↦ 1) F) (n k : ℕ) :
    T n k = b₁ ^ k * (k.factorial : R) * F n k := by
  have hT' : IsTriangularRec a (fun _ k ↦ (0 : R) + b₁ * (k : R)) T := by simpa using hT
  have hfac : degenerateDescFactorial (-b₁) b₁ k = b₁ ^ k * (k.factorial : R) := by
    induction k with
    | zero => simp
    | succ k ih => rw [degenerateDescFactorial_succ, ih, Nat.factorial_succ]; push_cast; ring
  rw [cor1 hT' hF n k, zero_add, hfac]

/-- Explicit formula when `a = gkpCoeff a₂ a₁ a₀` and `b = gkpCoeff 0 b₁ b₀`
(`Corollary \ref{corrnerw}`). -/
theorem corrnerw {R : Type*} [CommRing R] {a₂ a₁ a₀ b₁ b₀ : R} {T : ℕ → ℕ → R}
    (hT : IsTriangularRec (gkpCoeff a₂ a₁ a₀) (gkpCoeff 0 b₁ b₀) T) {n k : ℕ} (hk : k ≤ n) :
    T n k =
      degenerateDescFactorial (-b₁) (b₀ + b₁) k *
        ∑ p : IncreasingSeq (n - k) n,
          ∏ i : Fin (n - k), ((a₂ + a₁) * ((p.1 i).1 + 1 : R) - a₁ * (i.1 + 1 : R) + a₀) := by
  have hb : (fun (_ : ℕ) (k : ℕ) ↦ b₀ + b₁ * (k : R)) = gkpCoeff 0 b₁ b₀ := by
    funext _ k; simp [gkpCoeff_apply, add_comm]
  rw [← hb] at hT
  rw [cor1 hT (gkpUnitArray_isTriangularRec a₂ a₁ a₀) n k,
    cor11 (gkpUnitArray_isTriangularRec a₂ a₁ a₀) hk]

end GeneralPathFormulas

/-! ### 5. Combinatorial Applications (`Application \ref{appli1}`) -/

section Applications

section RingRecurrences

variable {R : Type*} [Ring R]

theorem rWhitneyFirst_succ_succ (m r : R) (n k : ℕ) :
    rWhitneyFirst m r (n + 1) (k + 1) =
      (-(m * (n : R)) - r) * rWhitneyFirst m r n (k + 1) + rWhitneyFirst m r n k := by
  simp only [rWhitneyFirst_apply, gkpUnitArray_apply, triangularArray_succ_succ, gkpCoeff_apply,
    Nat.cast_add, Nat.cast_one, one_mul]; congr 2; noncomm_ring

theorem lambdaMR_succ_succ (m r : R) (n k : ℕ) :
    lambdaMR m r (n + 1) (k + 1) =
      (m * (n : R) + ((k + 1 : ℕ) : R) + r) * lambdaMR m r n (k + 1) + lambdaMR m r n k := by
  simp only [lambdaMR_apply, gkpUnitArray_apply, triangularArray_succ_succ, gkpCoeff_apply,
    Nat.cast_add, Nat.cast_one, one_mul]; congr 2; noncomm_ring

end RingRecurrences

section SemiringRecurrences

variable {R : Type*} [Semiring R]

theorem rWhitneySecond_succ_succ (m r : R) (n k : ℕ) :
    rWhitneySecond m r (n + 1) (k + 1) =
      (m * ((k + 1 : ℕ) : R) + r) * rWhitneySecond m r n (k + 1) + rWhitneySecond m r n k := by
  simp [rWhitneySecond_apply, gkpUnitArray_apply]

theorem capLambdaMRS_succ_succ (m r s : R) (n k : ℕ) :
    capLambdaMRS m r s (n + 1) (k + 1) =
      (m * (((n + 1 : ℕ) : R) + ((k + 1 : ℕ) : R)) + r + s) * capLambdaMRS m r s n (k + 1) +
        capLambdaMRS m r s n k := by
  simp only [capLambdaMRS_apply, gkpUnitArray_apply, triangularArray_succ_succ, gkpCoeff_apply,
    one_mul]; rw [mul_add, ← add_assoc]

theorem tauMR_succ_succ (m r : R) (n k : ℕ) :
    tauMR m r (n + 1) (k + 1) =
      (m * (((n + 1 : ℕ) : R) + ((k + 1 : ℕ) : R) + r)) * tauMR m r n (k + 1) +
        tauMR m r n k := by
  simp only [tauMR_apply, gkpUnitArray_apply, triangularArray_succ_succ, gkpCoeff_apply, one_mul]
  rw [mul_add, mul_add]

end SemiringRecurrences

section PathSumFormulas

variable {R : Type*} [CommRing R]

private theorem gkpUnitArray_eq_sum (a₂ a₁ a₀ : R) {n k : ℕ} (hk : k ≤ n)
    (f : IncreasingSeq (n - k) n → Fin (n - k) → R)
    (hf : ∀ p i, (a₂ + a₁) * ((p.1 i).1 + 1 : R) - a₁ * (i.1 + 1 : R) + a₀ = f p i) :
    gkpUnitArray a₂ a₁ a₀ n k = ∑ p : IncreasingSeq (n - k) n, ∏ i : Fin (n - k), f p i := by
  rw [cor11 (gkpUnitArray_isTriangularRec a₂ a₁ a₀) hk]
  exact Finset.sum_congr rfl fun p _ ↦ Finset.prod_congr rfl fun i _ ↦ hf p i

/-- Canonical `Combinatorics.generalizedStirling α β r` equals `gkpUnitArray (-α) β (α + r)`. -/
theorem generalizedStirling_eq_gkpUnitArray (α β r : R) :
    Combinatorics.generalizedStirling α β r = gkpUnitArray (-α) β (α + r) := by
  funext n k; rw [gkpUnitArray_apply]
  refine eq_triangularArray_of_rec
    ⟨⟨Combinatorics.generalizedStirling_zero_zero α β r,
      fun _ _ h ↦ Combinatorics.generalizedStirling_eq_zero_of_lt α β r h⟩,
      fun n ↦ ?_, fun n k ↦ ?_⟩ n k
  · rw [Combinatorics.generalizedStirling_succ_zero, gkpCoeff_apply]; push_cast; ring
  · rw [Combinatorics.generalizedStirling_succ_succ, gkpCoeff_apply]; push_cast; ring

/-- Explicit path-sum formula for `Combinatorics.generalizedStirling` (`\eqref{genestir}`). -/
theorem generalizedStirling_eq_sum (α β r : R) {n k : ℕ} (hk : k ≤ n) :
    Combinatorics.generalizedStirling α β r n k =
      ∑ p : IncreasingSeq (n - k) n,
        ∏ i : Fin (n - k), ((β - α) * ((p.1 i).1 + 1 : R) - β * (i.1 + 1 : R) + (α + r)) := by
  rw [generalizedStirling_eq_gkpUnitArray]
  exact gkpUnitArray_eq_sum (-α) β (α + r) hk _ fun _ _ ↦ by ring

theorem rWhitneyFirst_eq_generalizedStirling (m r : R) :
    rWhitneyFirst m r = Combinatorics.generalizedStirling m 0 (-r) := by
  rw [rWhitneyFirst_def, generalizedStirling_eq_gkpUnitArray, sub_eq_add_neg]

theorem rWhitneySecond_eq_generalizedStirling (m r : R) :
    rWhitneySecond m r = Combinatorics.generalizedStirling 0 m r := by
  rw [rWhitneySecond_def, generalizedStirling_eq_gkpUnitArray, neg_zero, zero_add]

theorem rWhitneyFirst_eq_sum (m r : R) {n k : ℕ} (hk : k ≤ n) :
    rWhitneyFirst m r n k =
      ∑ p : IncreasingSeq (n - k) n,
        ∏ i : Fin (n - k), ((-m) * ((p.1 i).1 + 1 : R) + (m - r)) := by
  rw [rWhitneyFirst_def]; exact gkpUnitArray_eq_sum (-m) 0 (m - r) hk _ fun _ _ ↦ by ring

theorem rWhitneySecond_eq_sum (m r : R) {n k : ℕ} (hk : k ≤ n) :
    rWhitneySecond m r n k =
      ∑ p : IncreasingSeq (n - k) n,
        ∏ i : Fin (n - k), (m * ((p.1 i).1 + 1 : R) - m * (i.1 + 1 : R) + r) := by
  rw [rWhitneySecond_def]; exact gkpUnitArray_eq_sum 0 m r hk _ fun _ _ ↦ by ring

theorem lambdaMR_eq_sum (m r : R) {n k : ℕ} (hk : k ≤ n) :
    lambdaMR m r n k =
      ∑ p : IncreasingSeq (n - k) n,
        ∏ i : Fin (n - k), ((m + 1) * ((p.1 i).1 + 1 : R) - (i.1 + 1 : R) - m + r) := by
  rw [lambdaMR_def]; exact gkpUnitArray_eq_sum m 1 (-m + r) hk _ fun _ _ ↦ by ring

theorem capLambdaMRS_eq_sum (m r s : R) {n k : ℕ} (hk : k ≤ n) :
    capLambdaMRS m r s n k =
      ∑ p : IncreasingSeq (n - k) n,
        ∏ i : Fin (n - k), (m * (2 * ((p.1 i).1 + 1 : R) - (i.1 + 1 : R)) + r + s) := by
  rw [capLambdaMRS_def]; exact gkpUnitArray_eq_sum m m (r + s) hk _ fun _ _ ↦ by ring

theorem rWhitneyLah_eq_sum (m r : R) {n k : ℕ} (hk : k ≤ n) :
    rWhitneyLah m r n k =
      ∑ p : IncreasingSeq (n - k) n,
        ∏ i : Fin (n - k), (m * (2 * ((p.1 i).1 + 1 : R) - (i.1 + 1 : R)) + 2 * r) := by
  rw [rWhitneyLah_def, capLambdaMRS_def]
  exact gkpUnitArray_eq_sum m m (r + r) hk _ fun _ _ ↦ by ring

theorem rLah_eq_sum (r : R) {n k : ℕ} (hk : k ≤ n) :
    rLah r n k =
      ∑ p : IncreasingSeq (n - k) n,
        ∏ i : Fin (n - k), (2 * ((p.1 i).1 + 1 : R) - (i.1 + 1 : R) + 2 * r) := by
  rw [rLah_def, capLambdaMRS_def]
  exact gkpUnitArray_eq_sum 1 1 (r + r) hk _ fun _ _ ↦ by ring

theorem tauMR_eq_sum (m r : R) {n k : ℕ} (hk : k ≤ n) :
    tauMR m r n k =
      ∑ p : IncreasingSeq (n - k) n,
        ∏ i : Fin (n - k), (m * (2 * ((p.1 i).1 + 1 : R) - (i.1 + 1 : R) + r)) := by
  rw [tauMR_def]; exact gkpUnitArray_eq_sum m m (m * r) hk _ fun _ _ ↦ by ring

end PathSumFormulas

end Applications

section ConcreteChecks

/-- Unconditional non-degenerate joint-hypothesis witness on `ℤ`, instantiating
`IsTriangularRec` on `gkpArray 2 3 5 0 7 11` and `gkpUnitArray 2 3 5` together with
`princitheo`, `cor1`, and `corrnerw`. -/
theorem latticePaths_nondegenerate_witness :
    IsTriangularRec (gkpCoeff (2 : ℤ) 3 5) (gkpCoeff (0 : ℤ) 7 11)
        (gkpArray (2 : ℤ) 3 5 0 7 11) ∧
      IsTriangularRec (gkpCoeff (2 : ℤ) 3 5) (fun _ _ ↦ 1) (gkpUnitArray (2 : ℤ) 3 5) ∧
      gkpArray (2 : ℤ) 3 5 0 7 11 3 1 = 5922 ∧
      gkpUnitArray (2 : ℤ) 3 5 3 1 = 329 ∧
      (gkpArray (2 : ℤ) 3 5 0 7 11 3 1 =
        ∑ σ : IncreasingSeq 1 3,
          (∏ i : Fin (3 - 1),
            gkpCoeff (2 : ℤ) 3 5 (((increasingSeqComplement (by omega : 1 ≤ 3) σ).1 i).1 + 1)
              (((increasingSeqComplement (by omega : 1 ≤ 3) σ).1 i).1 - i.1)) *
          (∏ i : Fin 1, gkpCoeff (0 : ℤ) 7 11 ((σ.1 i).1 + 1) (i.1 + 1))) ∧
      (gkpArray (2 : ℤ) 3 5 0 7 11 3 1 =
        degenerateDescFactorial (-(7 : ℤ)) ((11 : ℤ) + 7) 1 * gkpUnitArray (2 : ℤ) 3 5 3 1) ∧
      (gkpArray (2 : ℤ) 3 5 0 7 11 3 1 =
        degenerateDescFactorial (-(7 : ℤ)) ((11 : ℤ) + 7) 1 *
          ∑ p : IncreasingSeq (3 - 1) 3,
            ∏ i : Fin (3 - 1),
              (((2 : ℤ) + 3) * ((p.1 i).1 + 1 : ℤ) - 3 * (i.1 + 1 : ℤ) + 5)) := by
  have hT : IsTriangularRec (gkpCoeff (2 : ℤ) 3 5) (gkpCoeff (0 : ℤ) 7 11)
      (gkpArray (2 : ℤ) 3 5 0 7 11) := gkpArray_isTriangularRec 2 3 5 0 7 11
  have hF : IsTriangularRec (gkpCoeff (2 : ℤ) 3 5) (fun _ _ ↦ 1) (gkpUnitArray (2 : ℤ) 3 5) :=
    gkpUnitArray_isTriangularRec 2 3 5
  have hb : (fun (_ : ℕ) (k : ℕ) ↦ (11 : ℤ) + (7 : ℤ) * (k : ℤ)) = gkpCoeff (0 : ℤ) 7 11 := by
    funext _ k; simp [gkpCoeff_apply, add_comm]
  refine ⟨hT, hF, ?_, ?_, princitheo hT (by omega), ?_, ?_⟩
  · simp [gkpArray_apply, gkpCoeff_apply]
  · simp [gkpUnitArray_apply, gkpCoeff_apply]
  · exact cor1 (hb ▸ hT) hF 3 1
  · exact corrnerw hT (by omega)

end ConcreteChecks

end Papers.arxiv_2511_18351
