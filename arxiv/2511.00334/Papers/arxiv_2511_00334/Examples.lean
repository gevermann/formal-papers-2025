module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: César Bautista-Ramos, "Multiple breaks of
   log-concavity in the independence polynomials of trees", arXiv:2511.00334,
   https://arxiv.org/abs/2511.00334. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_00334.Trees
import Mathlib.Tactic.Ring

/-!
# Concrete Tree Examples: $TG_{2,5}$, $TG_{4,6}$, and $TG_{5,6}$

This module verifies the three concrete examples stated in the paper:
- `tgTree_2_5_isTree`, `tgTree_2_5_indepNum`, `tgTree_2_5_isLogConcaveBrokenAt_iff`, and
  `tgTree_2_5_not_isLogConcaveIndepSeq`: $TG_{2,5}$ is a tree whose independence polynomial has
  degree $37$ and breaks log-concavity at indices $34$ and $36$.
- `tgTree_4_6_isTree`, `tgTree_4_6_indepNum`, `tgTree_4_6_isLogConcaveBrokenAt_iff`, and
  `tgTree_4_6_not_isLogConcaveIndepSeq`: $TG_{4,6}$ is a tree whose independence polynomial has
  degree $85$ and breaks log-concavity at indices $78, 80, 82, 84$.
- `tgTree_5_6_isTree`, `tgTree_5_6_indepNum`, `tgTree_5_6_isLogConcaveBrokenAt_iff`, and
  `tgTree_5_6_not_isLogConcaveIndepSeq`: $TG_{5,6}$ is a tree whose independence polynomial has
  degree $106$ and breaks log-concavity at indices $97, 99, 101, 103, 105$.

All computations are verified directly in the Lean kernel under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2511_00334

open SimpleGraph Polynomial

/-! ### Computable list-polynomial evaluation for independence polynomials -/

private noncomputable def listToPoly : List ℕ → ℤ[X]
  | [] => 0
  | a :: l => Polynomial.C (a : ℤ) + Polynomial.X * listToPoly l

private lemma coeff_listToPoly (l : List ℕ) (k : ℕ) :
    (listToPoly l).coeff k = ((l.getD k 0 : ℕ) : ℤ) := by
  induction l generalizing k with
  | nil => simp [listToPoly]
  | cons a l ih =>
    cases k with
    | zero => simp [listToPoly]
    | succ k => simp [listToPoly, ih]

private def listAdd : List ℕ → List ℕ → List ℕ
  | [], l => l
  | l, [] => l
  | a :: l₁, b :: l₂ => (a + b) :: listAdd l₁ l₂

private lemma listToPoly_listAdd (l₁ l₂ : List ℕ) :
    listToPoly (listAdd l₁ l₂) = listToPoly l₁ + listToPoly l₂ := by
  induction l₁ generalizing l₂ with
  | nil => simp [listAdd, listToPoly]
  | cons a l₁ ih =>
    cases l₂ with
    | nil => simp [listAdd, listToPoly]
    | cons b l₂ =>
      simp only [listAdd, listToPoly, ih, Nat.cast_add, map_add]
      ring

private def listScale (c : ℕ) : List ℕ → List ℕ
  | [] => []
  | b :: l => (c * b) :: listScale c l

private lemma listToPoly_listScale (c : ℕ) (l : List ℕ) :
    listToPoly (listScale c l) = Polynomial.C (c : ℤ) * listToPoly l := by
  induction l with
  | nil => simp [listScale, listToPoly]
  | cons b l ih =>
    simp only [listScale, listToPoly, ih, Nat.cast_mul, map_mul]
    ring

private def listMul : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | a :: l₁, l₂ => listAdd (listScale a l₂) (0 :: listMul l₁ l₂)

private lemma listToPoly_listMul (l₁ l₂ : List ℕ) :
    listToPoly (listMul l₁ l₂) = listToPoly l₁ * listToPoly l₂ := by
  induction l₁ with
  | nil => simp [listMul, listToPoly]
  | cons a l₁ ih =>
    simp only [listMul, listToPoly_listAdd, listToPoly_listScale, listToPoly, ih,
      Nat.cast_zero, map_zero, zero_add]
    ring

private def listPow (l : List ℕ) : ℕ → List ℕ
  | 0 => [1]
  | n + 1 => listMul (listPow l n) l

private lemma listToPoly_listPow (l : List ℕ) (n : ℕ) :
    listToPoly (listPow l n) = listToPoly l ^ n := by
  induction n with
  | zero => simp [listPow, listToPoly]
  | succ n ih => rw [listPow, listToPoly_listMul, ih, pow_succ]

private lemma listToPoly_zero_cons (l : List ℕ) :
    listToPoly (0 :: l) = Polynomial.X * listToPoly l := by
  simp [listToPoly]

private lemma listToPoly_p1 : listToPoly [1, 1] = 1 + Polynomial.X := by
  simp [listToPoly]

private lemma listToPoly_p2 : listToPoly [1, 2] = 1 + 2 * Polynomial.X := by
  simp [listToPoly, mul_comm]

private def s2PolyList (t : ℕ) : List ℕ :=
  listAdd (listPow [1, 2] t) (0 :: listPow [1, 1] t)

private def t3PolyList (s2 : List ℕ) (t : ℕ) : List ℕ :=
  listAdd (listPow s2 3) (0 :: listPow [1, 2] (3 * t))

private def tgPolyList (m t : ℕ) : List ℕ :=
  let s2 := s2PolyList t
  let t3 := t3PolyList s2 t
  listAdd (listMul [1, 1] (listPow t3 m)) (0 :: listPow s2 (3 * m))

private lemma listToPoly_s2PolyList (t : ℕ) :
    listToPoly (s2PolyList t) = (starlikeTree t).independencePolynomial := by
  rw [s2PolyList, listToPoly_listAdd, listToPoly_zero_cons, listToPoly_listPow,
    listToPoly_listPow, listToPoly_p2, listToPoly_p1, independencePolynomial_starlikeTree_explicit]

private lemma listToPoly_t3PolyList (t : ℕ) :
    listToPoly (t3PolyList (s2PolyList t) t) = (tTree 3 t).independencePolynomial := by
  rw [t3PolyList, listToPoly_listAdd, listToPoly_zero_cons, listToPoly_listPow,
    listToPoly_listPow, listToPoly_s2PolyList, listToPoly_p2,
    independencePolynomial_tTree_explicit 3 t]

private lemma listToPoly_tgPolyList (m t : ℕ) :
    listToPoly (tgPolyList m t) = (tgTree m t).independencePolynomial := by
  dsimp [tgPolyList]
  rw [listToPoly_listAdd, listToPoly_listMul, listToPoly_zero_cons, listToPoly_listPow,
    listToPoly_listPow, listToPoly_p1, listToPoly_t3PolyList, listToPoly_s2PolyList,
    independencePolynomial_tgTree, independencePolynomial_pathGraph_one]

private lemma indepSetCount_tgTree_eq_getD (m t k : ℕ) :
    (tgTree m t).indepSetCount k = (tgPolyList m t).getD k 0 := by
  have h := congrArg (fun p : ℤ[X] ↦ p.coeff k) (listToPoly_tgPolyList m t)
  rw [coeff_listToPoly, PaperLib.SimpleGraph.coeff_independencePolynomial] at h
  exact Int.ofNat.inj h.symm

/-! ### Linear-time scan for log-concavity breaks -/

private def scanBreaks : List ℕ → ℕ → List ℕ
  | a :: b :: c :: rest, k =>
      let tail := scanBreaks (b :: c :: rest) (k + 1)
      if b * b < a * c then k :: tail else tail
  | _, _ => []

private lemma mem_scanBreaks_iff :
    ∀ (l : List ℕ) (s k : ℕ),
      k ∈ scanBreaks l s ↔
        s ≤ k ∧ k - s + 2 < l.length ∧
          l.getD (k - s + 1) 0 ^ 2 < l.getD (k - s) 0 * l.getD (k - s + 2) 0
  | [], _, _ => by simp [scanBreaks]
  | [_], _, _ => by simp [scanBreaks]
  | [_, _], _, _ => by simp [scanBreaks]
  | a :: b :: c :: rest, s, k => by
      have step_succ (hks : k ≠ s) :
          (s + 1 ≤ k ∧ k - (s + 1) + 2 < (b :: c :: rest).length ∧
            (b :: c :: rest).getD (k - (s + 1) + 1) 0 ^ 2 <
              (b :: c :: rest).getD (k - (s + 1)) 0 *
                (b :: c :: rest).getD (k - (s + 1) + 2) 0) ↔
          (s ≤ k ∧ k - s + 2 < (a :: b :: c :: rest).length ∧
            (a :: b :: c :: rest).getD (k - s + 1) 0 ^ 2 <
              (a :: b :: c :: rest).getD (k - s) 0 *
                (a :: b :: c :: rest).getD (k - s + 2) 0) := by
        constructor
        · rintro ⟨hle, hlen, hineq⟩
          have hsub : k - s = (k - (s + 1)) + 1 := by omega
          refine ⟨by omega, ?_, ?_⟩
          · simp only [List.length_cons] at hlen ⊢; omega
          · rw [hsub]; simpa [List.getD_cons_succ] using hineq
        · rintro ⟨hle, hlen, hineq⟩
          have hs1 : s + 1 ≤ k := by omega
          have hsub : k - s = (k - (s + 1)) + 1 := by omega
          refine ⟨hs1, ?_, ?_⟩
          · simp only [List.length_cons] at hlen ⊢; omega
          · rw [hsub] at hineq; simpa [List.getD_cons_succ] using hineq
      dsimp [scanBreaks]
      split_ifs with hlt
      · rw [List.mem_cons, mem_scanBreaks_iff (b :: c :: rest) (s + 1) k]
        by_cases hks : k = s
        · subst k
          simp only [true_or, le_refl, Nat.sub_self, zero_add, List.length_cons,
            List.getD_cons_zero, List.getD_cons_succ, pow_two, true_and, true_iff]
          exact ⟨by omega, hlt⟩
        · simp only [hks, false_or]
          exact step_succ hks
      · rw [mem_scanBreaks_iff (b :: c :: rest) (s + 1) k]
        by_cases hks : k = s
        · subst k
          simp only [Nat.sub_self, zero_add, List.getD_cons_zero, List.getD_cons_succ, pow_two]
          exact ⟨fun ⟨hle, _, _⟩ ↦ by omega, fun ⟨_, _, h⟩ ↦ absurd h hlt⟩
        · exact step_succ hks

private def verifyBreaks (m t d : ℕ) (expected : List ℕ) : Bool :=
  let p := tgPolyList m t
  decide (p.length = d + 1 ∧ scanBreaks p 1 = expected)

private lemma isLogConcaveBrokenAt_tgTree_iff_of_verifyBreaks {m t d : ℕ} {S : Finset ℕ}
    {L : List ℕ} (hd : 3 * (t + 1) * m + 1 = d) (hSL : ∀ k, k ∈ S ↔ k ∈ L)
    (hv : verifyBreaks m t d L = true) (k : ℕ) :
    (tgTree m t).IsLogConcaveBrokenAt k ↔ k ∈ S := by
  dsimp [verifyBreaks] at hv
  rw [decide_eq_true_iff] at hv
  rcases hv with ⟨hlen, hscan⟩
  rw [PaperLib.SimpleGraph.isLogConcaveBrokenAt_iff, indepNum_tgTree, hd, hSL, ← hscan,
    mem_scanBreaks_iff, hlen, indepSetCount_tgTree_eq_getD, indepSetCount_tgTree_eq_getD,
    indepSetCount_tgTree_eq_getD]
  constructor
  · rintro ⟨hk1, hkd, hineq⟩
    refine ⟨hk1, by omega, ?_⟩
    rwa [show k - 1 + 1 = k by omega, show k - 1 + 2 = k + 1 by omega]
  · rintro ⟨hk1, hkd, hineq⟩
    refine ⟨hk1, by omega, ?_⟩
    rwa [show k - 1 + 1 = k by omega, show k - 1 + 2 = k + 1 by omega] at hineq

/-! ### Concrete verification for $TG_{2,5}$, $TG_{4,6}$, and $TG_{5,6}$ -/

/-- The graph $TG_{2,5}$ is a tree. -/
theorem tgTree_2_5_isTree : (tgTree 2 5).IsTree :=
  isTree_tgTree 2 5

/-- The independence number of $TG_{2,5}$ is $37$. -/
theorem tgTree_2_5_indepNum : (tgTree 2 5).indepNum = 37 := by
  rw [indepNum_tgTree]

/-- The independence polynomial of $TG_{2,5}$ breaks log-concavity at indices $34$ and $36$. -/
theorem tgTree_2_5_isLogConcaveBrokenAt_iff (k : ℕ) :
    (tgTree 2 5).IsLogConcaveBrokenAt k ↔ k ∈ ({34, 36} : Finset ℕ) :=
  isLogConcaveBrokenAt_tgTree_iff_of_verifyBreaks (L := [34, 36]) rfl (by simp) (by decide) k

/-- The independence sequence of $TG_{2,5}$ is not log-concave. -/
theorem tgTree_2_5_not_isLogConcaveIndepSeq : ¬ (tgTree 2 5).IsLogConcaveIndepSeq :=
  ((tgTree_2_5_isLogConcaveBrokenAt_iff 34).mpr (by simp)).not_isLogConcaveIndepSeq

/-- The graph $TG_{4,6}$ is a tree. -/
theorem tgTree_4_6_isTree : (tgTree 4 6).IsTree :=
  isTree_tgTree 4 6

/-- The independence number of $TG_{4,6}$ is $85$. -/
theorem tgTree_4_6_indepNum : (tgTree 4 6).indepNum = 85 := by
  rw [indepNum_tgTree]

/-- The independence polynomial of $TG_{4,6}$ breaks log-concavity at indices
$78, 80, 82, 84$. -/
theorem tgTree_4_6_isLogConcaveBrokenAt_iff (k : ℕ) :
    (tgTree 4 6).IsLogConcaveBrokenAt k ↔ k ∈ ({78, 80, 82, 84} : Finset ℕ) :=
  isLogConcaveBrokenAt_tgTree_iff_of_verifyBreaks (L := [78, 80, 82, 84]) rfl (by simp)
    (by decide) k

/-- The independence sequence of $TG_{4,6}$ is not log-concave. -/
theorem tgTree_4_6_not_isLogConcaveIndepSeq : ¬ (tgTree 4 6).IsLogConcaveIndepSeq :=
  ((tgTree_4_6_isLogConcaveBrokenAt_iff 78).mpr (by simp)).not_isLogConcaveIndepSeq

/-- The graph $TG_{5,6}$ is a tree. -/
theorem tgTree_5_6_isTree : (tgTree 5 6).IsTree :=
  isTree_tgTree 5 6

/-- The independence number of $TG_{5,6}$ is $106$. -/
theorem tgTree_5_6_indepNum : (tgTree 5 6).indepNum = 106 := by
  rw [indepNum_tgTree]

/-- The independence polynomial of $TG_{5,6}$ breaks log-concavity at indices
$97, 99, 101, 103, 105$. -/
theorem tgTree_5_6_isLogConcaveBrokenAt_iff (k : ℕ) :
    (tgTree 5 6).IsLogConcaveBrokenAt k ↔ k ∈ ({97, 99, 101, 103, 105} : Finset ℕ) :=
  isLogConcaveBrokenAt_tgTree_iff_of_verifyBreaks (L := [97, 99, 101, 103, 105]) rfl (by simp)
    (by decide) k

/-- The independence sequence of $TG_{5,6}$ is not log-concave. -/
theorem tgTree_5_6_not_isLogConcaveIndepSeq : ¬ (tgTree 5 6).IsLogConcaveIndepSeq :=
  ((tgTree_5_6_isLogConcaveBrokenAt_iff 97).mpr (by simp)).not_isLogConcaveIndepSeq

end Papers.arxiv_2511_00334
