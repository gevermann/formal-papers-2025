module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kassie Archer, Aaron Geary, Robert P.
   Laudone, "Seaweed algebras with restricted part sizes", arXiv:2512.05890v3,
   https://arxiv.org/abs/2512.05890. Original paper copyright (c) 2026 Kassie Archer, Aaron Geary,
   Robert P. Laudone, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5
   of CC BY 4.0). Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original authors is implied.
   See README.md.
-/

public import Papers.arxiv_2512_05890.GeneratingFunctions
public import Papers.arxiv_2512_05890.OddPartsIndex
public import Papers.arxiv_2512_05890.Structure
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Alternating Sum of `{1, 2}` Meanders by Index (Theorem 7.1)

Formalization of Section 7 (`lines 1657–1679`) of Kassie Archer, Aaron Geary, and Robert P.
Laudone, *Seaweed algebras with restricted part sizes* (`arXiv:2512.05890v3`), under standard Lean
axioms:
- `altInvList`, `altInv`: recursive sign-reversing almost-involution `φ` on
  `\mathcal{M}_n^{\{1,2\}}`.
- `altFixedList`, `altFixedMeander`, `altInv_eq_self_iff_eq_altFixedMeander`: exact fixed-point
  characterization (empty for `n ≡ 2 (mod 3)` and unique `(1, 2, …)` of index `n` otherwise).
- `neg_one_pow_meanderIndex_altInv`: parity flip
  `(-1)^{\mathrm{ind}(φ(M))} = -(-1)^{\mathrm{ind}(M)}` on every non-fixed meander.
- `alternatingSum_one_two`: Theorem 7.1, evaluating `\sum_{k=1}^n (-1)^k a_{n,k}^{\{1,2\}}` mod `6`.
-/

public section

namespace Papers.arxiv_2512_05890

/-! ### Recursive almost-involution `φ` on `{1, 2}` meanders -/

/-- List-level recursive almost-involution `φ` (`lines 1672–1678`) on pairs of block lists. -/
@[expose] def altInvList : List ℕ × List ℕ → List ℕ × List ℕ
  | (1 :: 1 :: u', l) => (2 :: u', l)
  | (2 :: u', l) => (1 :: 1 :: u', l)
  | (1 :: 2 :: u', 1 :: 1 :: l') => (1 :: 2 :: u', 2 :: l')
  | (1 :: 2 :: u', 2 :: l') => (1 :: 2 :: u', 1 :: 1 :: l')
  | (1 :: 2 :: u', 1 :: 2 :: l') =>
    let r := altInvList (u', l')
    (1 :: 2 :: r.1, 1 :: 2 :: r.2)
  | p => p

private lemma altInvList_cases (u l : List ℕ) :
    (∃ u', u = 1 :: 1 :: u' ∧ altInvList (u, l) = (2 :: u', l)) ∨
    (∃ u', u = 2 :: u' ∧ altInvList (u, l) = (1 :: 1 :: u', l)) ∨
    (∃ u' l', u = 1 :: 2 :: u' ∧ l = 1 :: 1 :: l' ∧
      altInvList (u, l) = (1 :: 2 :: u', 2 :: l')) ∨
    (∃ u' l', u = 1 :: 2 :: u' ∧ l = 2 :: l' ∧
      altInvList (u, l) = (1 :: 2 :: u', 1 :: 1 :: l')) ∨
    (∃ u' l', u = 1 :: 2 :: u' ∧ l = 1 :: 2 :: l' ∧
      altInvList (u, l) =
        (1 :: 2 :: (altInvList (u', l')).1, 1 :: 2 :: (altInvList (u', l')).2)) ∨
    altInvList (u, l) = (u, l) := by
  rcases u with _ | ⟨_ | _ | _ | a, u1⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by simp [altInvList])))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by simp [altInvList])))))
  · rcases u1 with _ | ⟨_ | _ | _ | b, u'⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by simp [altInvList])))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by simp [altInvList])))))
    · exact Or.inl ⟨u', rfl, by simp [altInvList]⟩
    · rcases l with _ | ⟨_ | _ | _ | c, l1⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by simp [altInvList])))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by simp [altInvList])))))
      · rcases l1 with _ | ⟨_ | _ | _ | d, l'⟩
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by simp [altInvList])))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by simp [altInvList])))))
        · exact Or.inr (Or.inr (Or.inl ⟨u', l', rfl, rfl, by simp [altInvList]⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inl ⟨u', l', rfl, rfl, by simp [altInvList]⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by simp [altInvList])))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨u', l1, rfl, rfl, by simp [altInvList]⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by simp [altInvList])))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by simp [altInvList])))))
  · exact Or.inr (Or.inl ⟨u1, rfl, by simp [altInvList]⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by simp [altInvList])))))

private lemma altInvList_pos :
    ∀ u l : List ℕ, (∀ x ∈ u, 0 < x) → (∀ x ∈ l, 0 < x) →
      (∀ x ∈ (altInvList (u, l)).1, 0 < x) ∧ (∀ x ∈ (altInvList (u, l)).2, 0 < x) := by
  intro u
  induction u using List.rec with
  | nil =>
    intro l hu hl
    simp only [altInvList]
    exact ⟨fun x hx ↦ hu x hx, hl⟩
  | cons a u_tl _ =>
    intro l
    have hstrong : ∀ m : ℕ, ∀ u l : List ℕ, u.length ≤ m →
        (∀ x ∈ u, 0 < x) → (∀ x ∈ l, 0 < x) →
        (∀ x ∈ (altInvList (u, l)).1, 0 < x) ∧ (∀ x ∈ (altInvList (u, l)).2, 0 < x) := by
      intro m
      induction m with
      | zero =>
        intro u l hlen hu hl
        cases u with
        | nil =>
          simp only [altInvList]
          exact ⟨fun x hx ↦ hu x hx, hl⟩
        | cons _ _ => simp at hlen
      | succ m ih =>
        intro u l hlen hu hl
        rcases altInvList_cases u l with
          ⟨u', rfl, heq⟩ | ⟨u', rfl, heq⟩ | ⟨u', l', rfl, rfl, heq⟩ |
          ⟨u', l', rfl, rfl, heq⟩ | ⟨u', l', rfl, rfl, heq⟩ | heq <;> rw [heq]
        · refine ⟨fun x hx ↦ ?_, hl⟩
          rcases List.mem_cons.mp hx with rfl | hx'
          · decide
          · exact hu x (by simp [hx'])
        · refine ⟨fun x hx ↦ ?_, hl⟩
          rcases List.mem_cons.mp hx with rfl | hx'
          · decide
          · rcases List.mem_cons.mp hx' with rfl | hx''
            · decide
            · exact hu x (by simp [hx''])
        · refine ⟨hu, fun x hx ↦ ?_⟩
          rcases List.mem_cons.mp hx with rfl | hx'
          · decide
          · exact hl x (by simp [hx'])
        · refine ⟨hu, fun x hx ↦ ?_⟩
          rcases List.mem_cons.mp hx with rfl | hx'
          · decide
          · rcases List.mem_cons.mp hx' with rfl | hx''
            · decide
            · exact hl x (by simp [hx''])
        · have hih := ih u' l' (by simp at hlen; omega)
            (fun x hx ↦ hu x (by simp [hx])) (fun x hx ↦ hl x (by simp [hx]))
          refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
          · rcases List.mem_cons.mp hx with rfl | hx'
            · decide
            · rcases List.mem_cons.mp hx' with rfl | hx''
              · decide
              · exact hih.1 x hx''
          · rcases List.mem_cons.mp hx with rfl | hx'
            · decide
            · rcases List.mem_cons.mp hx' with rfl | hx''
              · decide
              · exact hih.2 x hx''
        · exact ⟨hu, hl⟩
    exact hstrong (a :: u_tl).length (a :: u_tl) l le_rfl

private lemma altInvList_sum :
    ∀ u l : List ℕ, (altInvList (u, l)).1.sum = u.sum ∧ (altInvList (u, l)).2.sum = l.sum := by
  have hstrong : ∀ m : ℕ, ∀ u l : List ℕ, u.length ≤ m →
      (altInvList (u, l)).1.sum = u.sum ∧ (altInvList (u, l)).2.sum = l.sum := by
    intro m
    induction m with
    | zero =>
      intro u l hlen
      cases u with
      | nil => simp [altInvList]
      | cons _ _ => simp at hlen
    | succ m ih =>
      intro u l hlen
      rcases altInvList_cases u l with
        ⟨u', rfl, heq⟩ | ⟨u', rfl, heq⟩ | ⟨u', l', rfl, rfl, heq⟩ |
        ⟨u', l', rfl, rfl, heq⟩ | ⟨u', l', rfl, rfl, heq⟩ | heq <;> rw [heq]
      · simp; omega
      · simp; omega
      · simp; omega
      · simp; omega
      · have hih := ih u' l' (by simp at hlen; omega)
        simp [hih.1, hih.2]
      · exact ⟨rfl, rfl⟩
  exact fun u l ↦ hstrong u.length u l le_rfl

private lemma altInvList_mem_one_two :
    ∀ u l : List ℕ, (∀ x ∈ u, x = 1 ∨ x = 2) → (∀ x ∈ l, x = 1 ∨ x = 2) →
      (∀ x ∈ (altInvList (u, l)).1, x = 1 ∨ x = 2) ∧
      (∀ x ∈ (altInvList (u, l)).2, x = 1 ∨ x = 2) := by
  have hstrong : ∀ m : ℕ, ∀ u l : List ℕ, u.length ≤ m →
      (∀ x ∈ u, x = 1 ∨ x = 2) → (∀ x ∈ l, x = 1 ∨ x = 2) →
      (∀ x ∈ (altInvList (u, l)).1, x = 1 ∨ x = 2) ∧
      (∀ x ∈ (altInvList (u, l)).2, x = 1 ∨ x = 2) := by
    intro m
    induction m with
    | zero =>
      intro u l hlen hu hl
      cases u with
      | nil =>
        simp only [altInvList]
        exact ⟨fun x hx ↦ hu x hx, hl⟩
      | cons _ _ => simp at hlen
    | succ m ih =>
      intro u l hlen hu hl
      rcases altInvList_cases u l with
        ⟨u', rfl, heq⟩ | ⟨u', rfl, heq⟩ | ⟨u', l', rfl, rfl, heq⟩ |
        ⟨u', l', rfl, rfl, heq⟩ | ⟨u', l', rfl, rfl, heq⟩ | heq <;> rw [heq]
      · refine ⟨fun x hx ↦ ?_, hl⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact Or.inr rfl
        · exact hu x (by simp [hx'])
      · refine ⟨fun x hx ↦ ?_, hl⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact Or.inl rfl
        · rcases List.mem_cons.mp hx' with rfl | hx''
          · exact Or.inl rfl
          · exact hu x (by simp [hx''])
      · refine ⟨hu, fun x hx ↦ ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact Or.inr rfl
        · exact hl x (by simp [hx'])
      · refine ⟨hu, fun x hx ↦ ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact Or.inl rfl
        · rcases List.mem_cons.mp hx' with rfl | hx''
          · exact Or.inl rfl
          · exact hl x (by simp [hx''])
      · have hih := ih u' l' (by simp at hlen; omega)
          (fun x hx ↦ hu x (by simp [hx])) (fun x hx ↦ hl x (by simp [hx]))
        refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx'
          · exact Or.inl rfl
          · rcases List.mem_cons.mp hx' with rfl | hx''
            · exact Or.inr rfl
            · exact hih.1 x hx''
        · rcases List.mem_cons.mp hx with rfl | hx'
          · exact Or.inl rfl
          · rcases List.mem_cons.mp hx' with rfl | hx''
            · exact Or.inr rfl
            · exact hih.2 x hx''
      · exact ⟨hu, hl⟩
  exact fun u l ↦ hstrong u.length u l le_rfl

/-- `altInvList` is an involution on `List ℕ × List ℕ`. -/
theorem altInvList_involutive : ∀ p : List ℕ × List ℕ, altInvList (altInvList p) = p := by
  have hstrong : ∀ m : ℕ, ∀ u l : List ℕ, u.length ≤ m →
      altInvList (altInvList (u, l)) = (u, l) := by
    intro m
    induction m with
    | zero =>
      intro u l hlen
      cases u with
      | nil => simp [altInvList]
      | cons _ _ => simp at hlen
    | succ m ih =>
      intro u l hlen
      rcases altInvList_cases u l with
        ⟨u', rfl, heq⟩ | ⟨u', rfl, heq⟩ | ⟨u', l', rfl, rfl, heq⟩ |
        ⟨u', l', rfl, rfl, heq⟩ | ⟨u', l', rfl, rfl, heq⟩ | heq <;> rw [heq]
      · simp [altInvList]
      · simp [altInvList]
      · simp [altInvList]
      · simp [altInvList]
      · have hih := ih u' l' (by simp at hlen; omega)
        simp only [altInvList, hih]
      · exact heq
  exact fun ⟨u, l⟩ ↦ hstrong u.length u l le_rfl

/-- Recursive sign-reversing almost-involution `φ` (`lines 1672–1678`) on `Meander n`. -/
def altInv {n : ℕ} (M : Meander n) : Meander n where
  upper :=
    { blocks := (altInvList (M.upper.blocks, M.lower.blocks)).1
      blocks_pos := fun hx ↦ (altInvList_pos M.upper.blocks M.lower.blocks
        (fun _ h ↦ M.upper.blocks_pos h) (fun _ h ↦ M.lower.blocks_pos h)).1 _ hx
      blocks_sum := (altInvList_sum M.upper.blocks M.lower.blocks).1.trans M.upper.blocks_sum }
  lower :=
    { blocks := (altInvList (M.upper.blocks, M.lower.blocks)).2
      blocks_pos := fun hx ↦ (altInvList_pos M.upper.blocks M.lower.blocks
        (fun _ h ↦ M.upper.blocks_pos h) (fun _ h ↦ M.lower.blocks_pos h)).2 _ hx
      blocks_sum := (altInvList_sum M.upper.blocks M.lower.blocks).2.trans M.lower.blocks_sum }

@[simp]
theorem altInv_upper_blocks {n : ℕ} (M : Meander n) :
    (altInv M).upper.blocks = (altInvList (M.upper.blocks, M.lower.blocks)).1 := by
  unfold altInv
  rfl

@[simp]
theorem altInv_lower_blocks {n : ℕ} (M : Meander n) :
    (altInv M).lower.blocks = (altInvList (M.upper.blocks, M.lower.blocks)).2 := by
  unfold altInv
  rfl

/-- `altInv` is an involution on `Meander n`. -/
@[simp]
theorem altInv_involutive {n : ℕ} (M : Meander n) : altInv (altInv M) = M := by
  ext1 <;> ext1 <;> simp [altInvList_involutive]

/-- `altInv` preserves `{1, 2}` part-size restriction. -/
theorem altInv_hasPartsIn {n : ℕ} {M : Meander n} (hM : M.HasPartsIn {1, 2}) :
    (altInv M).HasPartsIn {1, 2} := by
  rw [Meander.hasPartsIn_iff, hasPartsIn_iff, hasPartsIn_iff] at hM ⊢
  have h12 := altInvList_mem_one_two M.upper.blocks M.lower.blocks
    (fun x hx ↦ by simpa using hM.1 x hx) (fun x hx ↦ by simpa using hM.2 x hx)
  exact ⟨fun b hb ↦ by rw [altInv_upper_blocks] at hb; simpa using h12.1 b hb,
    fun b hb ↦ by rw [altInv_lower_blocks] at hb; simpa using h12.2 b hb⟩

@[simp]
theorem altInv_hasPartsIn_iff {n : ℕ} (M : Meander n) :
    (altInv M).HasPartsIn {1, 2} ↔ M.HasPartsIn {1, 2} :=
  ⟨fun h ↦ altInv_involutive M ▸ altInv_hasPartsIn h, altInv_hasPartsIn⟩

/-! ### Fixed-point characterization (`altFixedList` and `altFixedMeander`) -/

/-- Canonical fixed-point block list `(1, 2, 1, 2, …)` of sum `n` for `n % 3 ≠ 2`. -/
@[expose] def altFixedList : ℕ → List ℕ
  | 0 => []
  | 1 => [1]
  | 2 => []
  | n + 3 => 1 :: 2 :: altFixedList n

@[simp] theorem altFixedList_zero : altFixedList 0 = [] := rfl
@[simp] theorem altFixedList_one : altFixedList 1 = [1] := rfl
@[simp] theorem altFixedList_add_three (n : ℕ) :
    altFixedList (n + 3) = 1 :: 2 :: altFixedList n := rfl

private lemma altFixedList_pos : ∀ n : ℕ, ∀ x ∈ altFixedList n, 0 < x
  | 0, _, h => by simp only [altFixedList, List.not_mem_nil] at h
  | 1, x, h => by simp only [altFixedList, List.mem_singleton] at h; omega
  | 2, _, h => by simp only [altFixedList, List.not_mem_nil] at h
  | n + 3, x, h => by
    rcases List.mem_cons.mp h with rfl | hx
    · decide
    · rcases List.mem_cons.mp hx with rfl | hx'
      · decide
      · exact altFixedList_pos n x hx'

private lemma altFixedList_mem_one_two : ∀ n : ℕ, ∀ x ∈ altFixedList n, x = 1 ∨ x = 2
  | 0, _, h => by simp only [altFixedList, List.not_mem_nil] at h
  | 1, x, h => by simp only [altFixedList, List.mem_singleton] at h; exact Or.inl h
  | 2, _, h => by simp only [altFixedList, List.not_mem_nil] at h
  | n + 3, x, h => by
    rcases List.mem_cons.mp h with rfl | hx
    · exact Or.inl rfl
    · rcases List.mem_cons.mp hx with rfl | hx'
      · exact Or.inr rfl
      · exact altFixedList_mem_one_two n x hx'

private lemma altFixedList_sum : ∀ n : ℕ, n % 3 ≠ 2 → (altFixedList n).sum = n
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, h => absurd rfl h
  | n + 3, h => by
    have hn : n % 3 ≠ 2 := by omega
    simp [altFixedList_sum n hn]
    omega

private lemma altFixedList_ne_two_cons (m : ℕ) (u' : List ℕ) :
    2 :: u' ≠ altFixedList m := by
  rcases m with _ | _ | _ | m <;> simp [altFixedList]

private lemma altFixedList_ne_one_one_cons {m : ℕ} (hm : m % 3 ≠ 2) (u' : List ℕ) :
    1 :: 1 :: u' ≠ altFixedList m := by
  rcases m with _ | _ | _ | m
  · simp [altFixedList]
  · simp [altFixedList]
  · exact absurd rfl hm
  · simp [altFixedList]

/-- Fixed-point composition `altFixedComp n` (`n % 3 ≠ 2`) with blocks `(1, 2, 1, 2, …)`. -/
def altFixedComp (n : ℕ) (hn : n % 3 ≠ 2) : Composition n where
  blocks := altFixedList n
  blocks_pos hx := altFixedList_pos n _ hx
  blocks_sum := altFixedList_sum n hn

@[simp]
theorem blocks_altFixedComp (n : ℕ) (hn : n % 3 ≠ 2) :
    (altFixedComp n hn).blocks = altFixedList n := by
  unfold altFixedComp
  rfl

/-- Canonical fixed-point meander `\frac{1|2|…}{1|2|…}` (`n % 3 ≠ 2`) of `altInv`. -/
def altFixedMeander (n : ℕ) (hn : n % 3 ≠ 2) : Meander n where
  upper := altFixedComp n hn
  lower := altFixedComp n hn

@[simp]
theorem altFixedMeander_upper (n : ℕ) (hn : n % 3 ≠ 2) :
    (altFixedMeander n hn).upper = altFixedComp n hn := by
  unfold altFixedMeander
  rfl

@[simp]
theorem altFixedMeander_lower (n : ℕ) (hn : n % 3 ≠ 2) :
    (altFixedMeander n hn).lower = altFixedComp n hn := by
  unfold altFixedMeander
  rfl

/-- `altFixedMeander n hn` lies in `\mathcal{M}_n^{\{1, 2\}}`. -/
theorem altFixedMeander_mem {n : ℕ} (hn : n % 3 ≠ 2) :
    altFixedMeander n hn ∈ restrictedMeanders {1, 2} n := by
  rw [mem_restrictedMeanders_iff, Meander.hasPartsIn_iff]
  refine ⟨?_, ?_⟩ <;> rw [hasPartsIn_iff] <;> intro b hb <;>
    simp only [altFixedMeander_upper, altFixedMeander_lower, blocks_altFixedComp] at hb <;>
    exact by simpa using altFixedList_mem_one_two n b hb

private lemma altInvList_fixed_iff :
    ∀ (n : ℕ) (u l : List ℕ),
      (∀ x ∈ u, x = 1 ∨ x = 2) → (∀ x ∈ l, x = 1 ∨ x = 2) →
      u.sum = n → l.sum = n →
      (altInvList (u, l) = (u, l) ↔ u = altFixedList n ∧ l = altFixedList n ∧ n % 3 ≠ 2) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro u l hu hl hsu hsl
    rcases u with _ | ⟨a, _ | ⟨b, u'⟩⟩
    · have hn0 : n = 0 := by simpa using hsu.symm
      subst hn0
      have hl0 : l = [] := by
        cases l with
        | nil => rfl
        | cons y ys => have := hl y (by simp); simp at hsl; omega
      subst hl0
      simp [altInvList]
    · have ha := hu a (by simp)
      rcases ha with rfl | rfl
      · have hn1 : n = 1 := by simpa using hsu.symm
        subst hn1
        have hl1 : l = [1] := by
          rcases l with _ | ⟨y, _ | ⟨z, zs⟩⟩
          · simp at hsl
          · have hy := hl y (by simp)
            simp only [List.sum_cons, List.sum_nil, add_zero] at hsl
            subst hsl; rfl
          · have hy := hl y (by simp); have hz := hl z (by simp); simp at hsl; omega
        subst hl1
        simp [altInvList]
      · have hn2 : n = 2 := by simpa using hsu.symm
        subst hn2
        simp [altInvList]
    · rcases hu a (by simp) with rfl | rfl
      · rcases hu b (by simp) with rfl | rfl
        · constructor
          · intro h; simp [altInvList] at h
          · rintro ⟨heq, _, hmod⟩; exact absurd heq (altFixedList_ne_one_one_cons hmod u')
        · have hn3 : 3 ≤ n := by simp at hsu; omega
          rcases l with _ | ⟨c, _ | ⟨d, l'⟩⟩
          · simp at hsl; omega
          · have hc := hl c (by simp); simp at hsl; omega
          · rcases hl c (by simp) with rfl | rfl
            · rcases hl d (by simp) with rfl | rfl
              · constructor
                · intro h; simp [altInvList] at h
                · rintro ⟨_, heq, hmod⟩; exact absurd heq (altFixedList_ne_one_one_cons hmod l')
              · have ih' := ih (n - 3) (by omega) u' l'
                  (fun x hx ↦ hu x (by simp [hx])) (fun x hx ↦ hl x (by simp [hx]))
                  (by simp at hsu; omega) (by simp at hsl; omega)
                simp only [altInvList, Prod.mk.injEq, List.cons.injEq, true_and]
                rw [show n = (n - 3) + 3 by omega, altFixedList_add_three]
                simp only [Nat.add_mod_right, List.cons.injEq, true_and]
                simpa [Prod.ext_iff] using ih'
            · constructor
              · intro h; simp [altInvList] at h
              · rintro ⟨_, heq, _⟩; exact absurd heq (altFixedList_ne_two_cons n (d :: l'))
      · constructor
        · intro h; simp [altInvList] at h
        · rintro ⟨heq, _, _⟩; exact absurd heq (altFixedList_ne_two_cons n (b :: u'))

/-- Fixed-point characterization for `altInv` on `restrictedMeanders {1, 2} n`. -/
theorem altInv_eq_self_iff {n : ℕ} {M : Meander n} (hM : M ∈ restrictedMeanders {1, 2} n) :
    altInv M = M ↔
      M.upper.blocks = altFixedList n ∧ M.lower.blocks = altFixedList n ∧ n % 3 ≠ 2 := by
  rw [mem_restrictedMeanders_iff, Meander.hasPartsIn_iff, hasPartsIn_iff, hasPartsIn_iff] at hM
  have hiff := altInvList_fixed_iff n M.upper.blocks M.lower.blocks
    (fun x hx ↦ by simpa using hM.1 x hx) (fun x hx ↦ by simpa using hM.2 x hx)
    M.upper.blocks_sum M.lower.blocks_sum
  constructor
  · intro h
    refine hiff.mp (Prod.ext ?_ ?_)
    · simpa [altInv_upper_blocks] using congr_arg (fun X : Meander n ↦ X.upper.blocks) h
    · simpa [altInv_lower_blocks] using congr_arg (fun X : Meander n ↦ X.lower.blocks) h
  · intro h
    have heq := hiff.mpr h
    ext1 <;> ext1
    · simpa [altInv_upper_blocks] using congr_arg Prod.fst heq
    · simpa [altInv_lower_blocks] using congr_arg Prod.snd heq

/-- When `n % 3 = 2`, `altInv` has no fixed points on `\mathcal{M}_n^{\{1, 2\}}`. -/
theorem altInv_ne_self_of_mod_three_eq_two {n : ℕ} (hn : n % 3 = 2) {M : Meander n}
    (hM : M ∈ restrictedMeanders {1, 2} n) : altInv M ≠ M := by
  intro h
  have := (altInv_eq_self_iff hM).mp h
  omega

/-- When `n % 3 ≠ 2`, `altFixedMeander n hn` is the unique fixed point of `altInv` in
`\mathcal{M}_n^{\{1, 2\}}`. -/
theorem altInv_eq_self_iff_eq_altFixedMeander {n : ℕ} (hn : n % 3 ≠ 2) {M : Meander n}
    (hM : M ∈ restrictedMeanders {1, 2} n) : altInv M = M ↔ M = altFixedMeander n hn := by
  rw [altInv_eq_self_iff hM]
  constructor
  · rintro ⟨hu, hl, _⟩
    ext1 <;> ext1 <;> simp [hu, hl]
  · rintro rfl
    exact ⟨by simp, by simp, hn⟩

private lemma meander_index_add_of_split {a b n : ℕ} (hab : a + b = n)
    (A : Meander a) (B : Meander b) (M : Meander n)
    (hu : M.upper.blocks = A.upper.blocks ++ B.upper.blocks)
    (hl : M.lower.blocks = A.lower.blocks ++ B.lower.blocks) :
    M.meanderIndex = A.meanderIndex + B.meanderIndex := by
  have hM : M = (A.directSum B).cast hab := by
    ext1 <;> ext1 <;> simp [Meander.directSum_upper, Meander.directSum_lower, hu, hl]
  rw [hM, Meander.meanderIndex_cast, Meander.meanderIndex_directSum]

/-- The unique fixed point `altFixedMeander n hn` (`n % 3 ≠ 2`) has index `n`. -/
theorem meanderIndex_altFixedMeander :
    ∀ (n : ℕ) (hn : n % 3 ≠ 2), (altFixedMeander n hn).meanderIndex = n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    rcases n with _ | _ | _ | n
    · simp
    · have h1 : altFixedMeander 1 hn =
          ⟨compOfList [1] (by decide), compOfList [1] (by decide)⟩ := by
        ext1 <;> ext1 <;> simp [altFixedList]
      rw [h1, Meander.meanderIndex_eq_compIndex]
      decide
    · exact absurd rfl hn
    · have hn0 : n % 3 ≠ 2 := by omega
      have h3eq : altFixedMeander 3 (by decide) =
          ⟨compOfList [1, 2] (by decide), compOfList [1, 2] (by decide)⟩ := by
        ext1 <;> ext1 <;> simp [altFixedList]
      have h3 : (altFixedMeander 3 (by decide)).meanderIndex = 3 := by
        rw [h3eq, Meander.meanderIndex_eq_compIndex]
        decide
      have hsp := meander_index_add_of_split (a := 3) (b := n) (n := n + 3) (by omega)
        (altFixedMeander 3 (by decide)) (altFixedMeander n hn0) (altFixedMeander (n + 3) hn)
        (by simp [altFixedList]) (by simp [altFixedList])
      rw [hsp, h3, ih n (by omega) hn0]
      omega

/-! ### Parity flip on non-fixed points of `altInv` -/

private lemma cycleCount_one_one_vs_two_of_one_two {n : ℕ} (hn : 3 ≤ n)
    (M₁ M₂ : Meander n) (u' l' : List ℕ)
    (hu₁ : M₁.upper.blocks = 1 :: 1 :: u') (hu₂ : M₂.upper.blocks = 2 :: u')
    (hl₁ : M₁.lower.blocks = 1 :: 2 :: l') (hl₂ : M₂.lower = M₁.lower) :
    M₁.cycleCount = M₂.cycleCount := by
  have hM₁_u0 : M₁.upperArc ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
    apply Fin.ext
    simp [Meander.upperArc_def, coe_compArcPerm_apply, hu₁]
  have hM₁_u1 : M₁.upperArc ⟨1, by omega⟩ = ⟨1, by omega⟩ := by
    apply Fin.ext
    simp [Meander.upperArc_def, coe_compArcPerm_apply, hu₁]
  have hM₂_u1 : M₂.upperArc ⟨1, by omega⟩ = ⟨0, by omega⟩ := by
    apply Fin.ext
    simp [Meander.upperArc_def, coe_compArcPerm_apply, hu₂]
  have hM₂_l0 : M₂.lowerArc ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
    apply Fin.ext
    simp [Meander.lowerArc_def, coe_compArcPerm_apply, hl₂, hl₁]
  have hU_ge : ∀ v : Fin n, 2 ≤ v.val → M₁.upperArc v = M₂.upperArc v := fun v hv ↦ by
    apply Fin.ext
    simp only [Meander.upperArc_def, coe_compArcPerm_apply, hu₁, hu₂, listArcVal_cons]
    have h1 : ¬ v.val < 1 := by omega
    have h2 : ¬ v.val - 1 < 1 := by omega
    have h3 : ¬ v.val < 2 := by omega
    simp only [h1, h2, h3, ↓reduceIte]
    rw [show v.val - 1 - 1 = v.val - 2 by omega]
    omega
  have hL_eq : M₁.lowerArc = M₂.lowerArc := by
    ext v
    simp [Meander.lowerArc_def, coe_compArcPerm_apply, hl₂]
  have reach_transfer₁ : ∀ u : Fin n,
      (∀ y, M₁.meanderGraph.Reachable u y → 2 ≤ y.val) →
      ∀ w, M₁.meanderGraph.Reachable u w ↔ M₂.meanderGraph.Reachable u w := by
    intro u hsafe w
    constructor
    · rintro ⟨wk⟩
      induction wk with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons a b _ hadj _ ih =>
        have hwa : ∀ y, M₁.meanderGraph.Reachable b y → 2 ≤ y.val :=
          fun y hy ↦ hsafe y ((SimpleGraph.Adj.reachable hadj).trans hy)
        have ha2 : 2 ≤ a.val := hsafe a (SimpleGraph.Reachable.refl a)
        rw [Meander.meanderGraph_adj] at hadj
        have hadj₂ : M₂.meanderGraph.Adj a b := by
          rw [Meander.meanderGraph_adj]
          refine ⟨hadj.1, ?_⟩
          rcases hadj.2 with h | h
          · exact Or.inl ((hU_ge a ha2).symm.trans h)
          · exact Or.inr (by rw [← hL_eq]; exact h)
        exact (SimpleGraph.Adj.reachable hadj₂).trans (ih hwa)
    · rintro ⟨wk⟩
      suffices ∀ {a b : Fin n}, M₂.meanderGraph.Walk a b →
          M₁.meanderGraph.Reachable u a → M₁.meanderGraph.Reachable u b from
        this wk (SimpleGraph.Reachable.refl u)
      intro a b wk'
      induction wk' with
      | nil => exact fun h ↦ h
      | @cons x y _ hadj _ ih =>
        intro hux
        have hx2 : 2 ≤ x.val := hsafe x hux
        rw [Meander.meanderGraph_adj] at hadj
        have hadj₁ : M₁.meanderGraph.Adj x y := by
          rw [Meander.meanderGraph_adj]
          refine ⟨hadj.1, ?_⟩
          rcases hadj.2 with h | h
          · exact Or.inl ((hU_ge x hx2).trans h)
          · exact Or.inr (by rw [hL_eq]; exact h)
        exact ih (hux.trans (SimpleGraph.Adj.reachable hadj₁))
  have reach_transfer₂ : ∀ u : Fin n,
      (∀ y, M₂.meanderGraph.Reachable u y → 2 ≤ y.val) →
      ∀ w, M₁.meanderGraph.Reachable u w ↔ M₂.meanderGraph.Reachable u w := by
    intro u hsafe w
    constructor
    · rintro ⟨wk⟩
      suffices ∀ {a b : Fin n}, M₁.meanderGraph.Walk a b →
          M₂.meanderGraph.Reachable u a → M₂.meanderGraph.Reachable u b from
        this wk (SimpleGraph.Reachable.refl u)
      intro a b wk'
      induction wk' with
      | nil => exact fun h ↦ h
      | @cons x y _ hadj _ ih =>
        intro hux
        have hx2 : 2 ≤ x.val := hsafe x hux
        rw [Meander.meanderGraph_adj] at hadj
        have hadj₂ : M₂.meanderGraph.Adj x y := by
          rw [Meander.meanderGraph_adj]
          refine ⟨hadj.1, ?_⟩
          rcases hadj.2 with h | h
          · exact Or.inl ((hU_ge x hx2).symm.trans h)
          · exact Or.inr (by rw [← hL_eq]; exact h)
        exact ih (hux.trans (SimpleGraph.Adj.reachable hadj₂))
    · rintro ⟨wk⟩
      induction wk with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons a b _ hadj _ ih =>
        have hwb : ∀ y, M₂.meanderGraph.Reachable b y → 2 ≤ y.val :=
          fun y hy ↦ hsafe y ((SimpleGraph.Adj.reachable hadj).trans hy)
        have ha2 : 2 ≤ a.val := hsafe a (SimpleGraph.Reachable.refl a)
        rw [Meander.meanderGraph_adj] at hadj
        have hadj₁ : M₁.meanderGraph.Adj a b := by
          rw [Meander.meanderGraph_adj]
          refine ⟨hadj.1, ?_⟩
          rcases hadj.2 with h | h
          · exact Or.inl ((hU_ge a ha2).trans h)
          · exact Or.inr (by rw [hL_eq]; exact h)
        exact (SimpleGraph.Adj.reachable hadj₁).trans (ih hwb)
  have hcyc₁_safe : ∀ u w : Fin n,
      M₁.isCycleAtBool u = true → M₁.meanderGraph.Reachable u w → 2 ≤ w.val := by
    intro u w hcyc hr
    rw [Meander.isCycleAtBool_def, List.all_eq_true] at hcyc
    have hw := hcyc w (List.mem_finRange w)
    rw [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, decide_eq_true_eq,
      decide_eq_true_eq] at hw
    have hne : M₁.upperArc w ≠ w :=
      (hw.resolve_left (by simp [(M₁.reachBool_eq_true_iff u w).mpr hr])).1
    by_contra hlt
    have h01 : w.val = 0 ∨ w.val = 1 := by omega
    rcases h01 with h0 | h1
    · exact hne (by rw [show w = ⟨0, by omega⟩ from Fin.ext h0, hM₁_u0])
    · exact hne (by rw [show w = ⟨1, by omega⟩ from Fin.ext h1, hM₁_u1])
  have hcyc₂_safe : ∀ u w : Fin n,
      M₂.isCycleAtBool u = true → M₂.meanderGraph.Reachable u w → 2 ≤ w.val := by
    intro u w hcyc hr
    rw [Meander.isCycleAtBool_def, List.all_eq_true] at hcyc
    have hcheck : ∀ y : Fin n, M₂.meanderGraph.Reachable u y → M₂.lowerArc y ≠ y := fun y hry ↦ by
      have hy := hcyc y (List.mem_finRange y)
      rw [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, decide_eq_true_eq,
        decide_eq_true_eq] at hy
      exact (hy.resolve_left (by simp [(M₂.reachBool_eq_true_iff u y).mpr hry])).2
    by_contra hlt
    have h01 : w.val = 0 ∨ w.val = 1 := by omega
    rcases h01 with h0 | h1
    · exact hcheck w hr (by rw [show w = ⟨0, by omega⟩ from Fin.ext h0, hM₂_l0])
    · have hr0 : M₂.meanderGraph.Reachable u ⟨0, by omega⟩ := by
        rw [show w = ⟨1, by omega⟩ from Fin.ext h1] at hr
        exact hr.trans (hM₂_u1 ▸ M₂.reachable_upperArc ⟨1, by omega⟩)
      exact hcheck ⟨0, by omega⟩ hr0 hM₂_l0
  have heq_of_transfer : ∀ u : Fin n,
      (∀ y, M₁.meanderGraph.Reachable u y → 2 ≤ y.val) →
      (∀ w, M₁.meanderGraph.Reachable u w ↔ M₂.meanderGraph.Reachable u w) →
      M₁.isMinInCompBool u = M₂.isMinInCompBool u ∧ M₁.isCycleAtBool u = M₂.isCycleAtBool u := by
    intro u hsafe hiff
    have hrbool : ∀ w : Fin n, M₁.reachBool u w = M₂.reachBool u w := fun w ↦
      Bool.eq_iff_iff.mpr (by rw [M₁.reachBool_eq_true_iff, M₂.reachBool_eq_true_iff, hiff w])
    constructor
    · simp only [Meander.isMinInCompBool_def]
      congr 1
      funext w
      rw [hrbool w]
    · simp only [Meander.isCycleAtBool_def]
      congr 1
      funext w
      by_cases h1 : M₁.reachBool u w = true
      · have h2 : 2 ≤ w.val := hsafe w ((M₁.reachBool_eq_true_iff u w).mp h1)
        rw [hrbool w, hU_ge w h2, congrFun (congrArg DFunLike.coe hL_eq) w]
      · have h1f : M₁.reachBool u w = false := Bool.eq_false_iff.mpr h1
        have h2f : M₂.reachBool u w = false := by rw [← hrbool w, h1f]
        simp [h1f, h2f]
  rw [M₁.cycleCount_eq_compCycleCount, M₂.cycleCount_eq_compCycleCount,
    Meander.compCycleCount_def, Meander.compCycleCount_def]
  congr 1
  funext u
  by_cases hc1 : M₁.isCycleAtBool u = true
  · have hsafe₁ := hcyc₁_safe u
    have hiff := reach_transfer₁ u (fun y hy ↦ hsafe₁ y hc1 hy)
    have heq := heq_of_transfer u (fun y hy ↦ hsafe₁ y hc1 hy) hiff
    rw [heq.1, heq.2]
  · by_cases hc2 : M₂.isCycleAtBool u = true
    · have hsafe₂ := hcyc₂_safe u
      have hiff := reach_transfer₂ u (fun y hy ↦ hsafe₂ y hc2 hy)
      have heq := heq_of_transfer u (fun y hy ↦ hsafe₂ y hc2 ((hiff y).mp hy)) hiff
      rw [heq.1, heq.2]
    · have hc1f : M₁.isCycleAtBool u = false := Bool.eq_false_iff.mpr hc1
      have hc2f : M₂.isCycleAtBool u = false := Bool.eq_false_iff.mpr hc2
      simp [hc1f, hc2f]

private lemma neg_one_pow_meanderIndex_one_one {n : ℕ}
    (M₁ M₂ : Meander n) (hM₁ : M₁.HasPartsIn {1, 2}) (u' : List ℕ)
    (hu₁ : M₁.upper.blocks = 1 :: 1 :: u') (hu₂ : M₂.upper.blocks = 2 :: u')
    (hl : M₁.lower = M₂.lower) :
    (-1 : ℤ) ^ M₂.meanderIndex = - (-1 : ℤ) ^ M₁.meanderIndex := by
  have hpartsL : ∀ x ∈ M₁.lower.blocks, x = 1 ∨ x = 2 := by
    intro x hx
    simpa using (hasPartsIn_iff.mp (Meander.hasPartsIn_iff.mp hM₁).2) x hx
  have hsum_u' : 2 + u'.sum = n := by
    have hs := congr_arg List.sum hu₁
    rw [M₁.upper.blocks_sum] at hs
    simp at hs
    omega
  have hu'_pos : ∀ {x}, x ∈ u' → 0 < x := fun hx ↦ M₁.upper.blocks_pos (hu₁ ▸ by simp [hx])
  rcases hlb : M₁.lower.blocks with _ | ⟨c, _ | ⟨d, l'⟩⟩
  · have hs := congr_arg List.sum hlb
    rw [M₁.lower.blocks_sum] at hs
    simp at hs
    omega
  · have hc := hpartsL c (hlb ▸ by simp)
    have hs := congr_arg List.sum hlb
    rw [M₁.lower.blocks_sum] at hs
    rcases hc with rfl | rfl
    · simp at hs; omega
    · let B : Meander (n - 2) :=
        ⟨⟨u', hu'_pos, by omega⟩, ⟨[], fun hx ↦ by simp at hx, by simp at hs ⊢; omega⟩⟩
      let A₁ : Meander 2 := ⟨compOfList [1, 1] (by decide), compOfList [2] (by decide)⟩
      let A₂ : Meander 2 := ⟨compOfList [2] (by decide), compOfList [2] (by decide)⟩
      have hi1 : A₁.meanderIndex = 1 := by rw [Meander.meanderIndex_eq_compIndex]; decide
      have hi2 : A₂.meanderIndex = 2 := by rw [Meander.meanderIndex_eq_compIndex]; decide
      have h1 := meander_index_add_of_split (a := 2) (b := n - 2) (n := n) (by omega) A₁ B M₁
        (by simpa [A₁, B] using hu₁) (by simpa [A₁, B] using hlb)
      have h2 := meander_index_add_of_split (a := 2) (b := n - 2) (n := n) (by omega) A₂ B M₂
        (by simpa [A₂, B] using hu₂) (by simpa [A₂, B, ← hl] using hlb)
      rw [h1, h2, hi1, hi2, show 2 + B.meanderIndex = (1 + B.meanderIndex) + 1 by omega, pow_succ]
      ring
  · have hl'_pos : ∀ {x}, x ∈ l' → 0 < x := fun hx ↦ M₁.lower.blocks_pos (hlb ▸ by simp [hx])
    have hsum_l : c + d + l'.sum = n := by
      have hs := congr_arg List.sum hlb
      rw [M₁.lower.blocks_sum] at hs
      simp at hs
      omega
    rcases hpartsL c (hlb ▸ by simp) with rfl | rfl
    · rcases hpartsL d (hlb ▸ by simp) with rfl | rfl
      · let B : Meander (n - 2) := ⟨⟨u', hu'_pos, by omega⟩, ⟨l', hl'_pos, by omega⟩⟩
        let A₁ : Meander 2 := ⟨compOfList [1, 1] (by decide), compOfList [1, 1] (by decide)⟩
        let A₂ : Meander 2 := ⟨compOfList [2] (by decide), compOfList [1, 1] (by decide)⟩
        have hi1 : A₁.meanderIndex = 2 := by rw [Meander.meanderIndex_eq_compIndex]; decide
        have hi2 : A₂.meanderIndex = 1 := by rw [Meander.meanderIndex_eq_compIndex]; decide
        have h1 := meander_index_add_of_split (a := 2) (b := n - 2) (n := n) (by omega) A₁ B M₁
          (by simpa [A₁, B] using hu₁) (by simpa [A₁, B] using hlb)
        have h2 := meander_index_add_of_split (a := 2) (b := n - 2) (n := n) (by omega) A₂ B M₂
          (by simpa [A₂, B] using hu₂) (by simpa [A₂, B, ← hl] using hlb)
        rw [h1, h2, hi1, hi2, show 2 + B.meanderIndex = (1 + B.meanderIndex) + 1 by omega,
          pow_succ]
        ring
      · have hn3 : 3 ≤ n := by omega
        have hcyc := cycleCount_one_one_vs_two_of_one_two hn3 M₁ M₂ u' l' hu₁ hu₂ hlb hl.symm
        have hp1 := two_mul_pathCount_eq_oddPartsCount M₁
        have hp2 := two_mul_pathCount_eq_oddPartsCount M₂
        have hodd : oddPartsCount M₁.upper = oddPartsCount M₂.upper + 2 := by
          rw [oddPartsCount_def, oddPartsCount_def, hu₁, hu₂]
          simp
        have hpath : M₁.pathCount = M₂.pathCount + 1 := by
          rw [hl] at hp1
          omega
        have hidx : M₁.meanderIndex = M₂.meanderIndex + 1 := by
          rw [Meander.meanderIndex_def, Meander.meanderIndex_def, hcyc, hpath]
          omega
        rw [hidx, pow_succ]
        ring
    · let B : Meander (n - 2) := ⟨⟨u', hu'_pos, by omega⟩, ⟨d :: l',
        fun {x} hx ↦ M₁.lower.blocks_pos (by rw [hlb]; simp [hx]), by simp; omega⟩⟩
      let A₁ : Meander 2 := ⟨compOfList [1, 1] (by decide), compOfList [2] (by decide)⟩
      let A₂ : Meander 2 := ⟨compOfList [2] (by decide), compOfList [2] (by decide)⟩
      have hi1 : A₁.meanderIndex = 1 := by rw [Meander.meanderIndex_eq_compIndex]; decide
      have hi2 : A₂.meanderIndex = 2 := by rw [Meander.meanderIndex_eq_compIndex]; decide
      have h1 := meander_index_add_of_split (a := 2) (b := n - 2) (n := n) (by omega) A₁ B M₁
        (by simpa [A₁, B] using hu₁) (by simpa [A₁, B] using hlb)
      have h2 := meander_index_add_of_split (a := 2) (b := n - 2) (n := n) (by omega) A₂ B M₂
        (by simpa [A₂, B] using hu₂) (by simpa [A₂, B, ← hl] using hlb)
      rw [h1, h2, hi1, hi2, show 2 + B.meanderIndex = (1 + B.meanderIndex) + 1 by omega, pow_succ]
      ring

/-- Every non-fixed meander `M ∈ \mathcal{M}_n^{\{1, 2\}}` changes index parity under `altInv`. -/
theorem neg_one_pow_meanderIndex_altInv :
    ∀ {n : ℕ} {M : Meander n}, M ∈ restrictedMeanders {1, 2} n → altInv M ≠ M →
      (-1 : ℤ) ^ (altInv M).meanderIndex = - (-1 : ℤ) ^ M.meanderIndex := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro M hM hne
    have hparts := (mem_restrictedMeanders_iff.mp hM)
    have hpU : ∀ x ∈ M.upper.blocks, x = 1 ∨ x = 2 := fun x hx ↦ by
      simpa using (hasPartsIn_iff.mp (Meander.hasPartsIn_iff.mp hparts).1) x hx
    have hpL : ∀ x ∈ M.lower.blocks, x = 1 ∨ x = 2 := fun x hx ↦ by
      simpa using (hasPartsIn_iff.mp (Meander.hasPartsIn_iff.mp hparts).2) x hx
    rcases hub : M.upper.blocks with _ | ⟨a, _ | ⟨b, u'⟩⟩
    · exfalso; apply hne; ext1 <;> ext1
      · simp [hub, altInvList]
      · have hln : M.lower.blocks = [] := by
          cases hl : M.lower.blocks with
          | nil => rfl
          | cons y ys =>
            have hs1 := M.upper.blocks_sum
            have hs2 := M.lower.blocks_sum
            have hym : y ∈ M.lower.blocks := by rw [hl]; simp
            have hy := M.lower.blocks_pos hym
            rw [hub] at hs1; rw [hl] at hs2; simp at hs1 hs2; omega
        simp [hub, hln, altInvList]
    · rcases hpU a (hub ▸ by simp) with rfl | rfl
      · exfalso; apply hne
        have hn1 : n = 1 := by
          have := M.upper.blocks_sum
          rw [hub] at this
          simpa using this.symm
        have hln : M.lower.blocks = [1] := by
          rcases hl : M.lower.blocks with _ | ⟨y, _ | ⟨z, zs⟩⟩
          · have := M.lower.blocks_sum; rw [hl] at this; simp at this; omega
          · have hs := M.lower.blocks_sum
            rw [hl] at hs
            simp only [List.sum_cons, List.sum_nil, add_zero] at hs
            rw [hs, hn1]
          · have hs := M.lower.blocks_sum
            have hym : y ∈ M.lower.blocks := by rw [hl]; simp
            have hzm : z ∈ M.lower.blocks := by rw [hl]; simp
            have hy := M.lower.blocks_pos hym
            have hz := M.lower.blocks_pos hzm
            rw [hl] at hs; simp at hs; omega
        ext1 <;> ext1 <;> simp [hub, hln, altInvList]
      · have h := neg_one_pow_meanderIndex_one_one (altInv M) M (altInv_hasPartsIn hparts) []
          (by simp [hub, altInvList]) hub (by ext1; simp [hub, altInvList])
        linarith
    · rcases hpU a (hub ▸ by simp) with rfl | rfl
      · rcases hpU b (hub ▸ by simp) with rfl | rfl
        · exact neg_one_pow_meanderIndex_one_one M (altInv M) hparts u' hub
            (by simp [hub, altInvList]) (by ext1; simp [hub, altInvList])
        · rcases hlb : M.lower.blocks with _ | ⟨c, _ | ⟨d, l'⟩⟩
          · have hs1 := M.upper.blocks_sum; have hs2 := M.lower.blocks_sum
            rw [hub] at hs1; rw [hlb] at hs2; simp at hs1 hs2; omega
          · have hc := hpL c (hlb ▸ by simp)
            have hs1 := M.upper.blocks_sum; have hs2 := M.lower.blocks_sum
            rw [hub] at hs1; rw [hlb] at hs2
            rcases hc with rfl | rfl
            · simp at hs1 hs2; omega
            · have hsw := neg_one_pow_meanderIndex_one_one (altInv M).swap M.swap
                (Meander.hasPartsIn_swap_iff.mpr (altInv_hasPartsIn hparts)) []
                (by simp [hub, hlb, altInvList]) (by simp [hlb])
                (by ext1; simp [hub, hlb, altInvList])
              simp only [Meander.meanderIndex_swap] at hsw
              linarith
          · rcases hpL c (hlb ▸ by simp) with rfl | rfl
            · rcases hpL d (hlb ▸ by simp) with rfl | rfl
              · have hsw := neg_one_pow_meanderIndex_one_one M.swap (altInv M).swap
                  (Meander.hasPartsIn_swap_iff.mpr hparts) l'
                  (by simp [hlb]) (by simp [hub, hlb, altInvList])
                  (by ext1; simp [hub, hlb, altInvList])
                simpa only [Meander.meanderIndex_swap] using hsw
              · have hn3 : 3 ≤ n := by
                  have := M.upper.blocks_sum; rw [hub] at this; simp at this; omega
                have hsu' : u'.sum = n - 3 := by
                  have := M.upper.blocks_sum; rw [hub] at this; simp at this; omega
                have hsl' : l'.sum = n - 3 := by
                  have := M.lower.blocks_sum; rw [hlb] at this; simp at this; omega
                let A := altFixedMeander 3 (by decide)
                let B : Meander (n - 3) :=
                  ⟨⟨u', fun {x} hx ↦ M.upper.blocks_pos (by rw [hub]; simp [hx]), hsu'⟩,
                   ⟨l', fun {x} hx ↦ M.lower.blocks_pos (by rw [hlb]; simp [hx]), hsl'⟩⟩
                have hB_mem : B ∈ restrictedMeanders {1, 2} (n - 3) := by
                  rw [mem_restrictedMeanders_iff, Meander.hasPartsIn_iff]
                  refine ⟨?_, ?_⟩ <;> rw [hasPartsIn_iff]
                  · intro x hx; have hx' : x ∈ u' := hx
                    simpa using hpU x (by rw [hub]; simp [hx'])
                  · intro x hx; have hx' : x ∈ l' := hx
                    simpa using hpL x (by rw [hlb]; simp [hx'])
                have hB_ne : altInv B ≠ B := fun hBeq ↦ hne (by
                  have h1 : (altInv B).upper.blocks = B.upper.blocks :=
                    congr_arg (fun X : Meander (n - 3) ↦ X.upper.blocks) hBeq
                  have h2 : (altInv B).lower.blocks = B.lower.blocks :=
                    congr_arg (fun X : Meander (n - 3) ↦ X.lower.blocks) hBeq
                  simp only [altInv_upper_blocks, altInv_lower_blocks, B] at h1 h2
                  ext1 <;> ext1 <;> simp [hub, hlb, altInvList, h1, h2])
                have hih := ih (n - 3) (by omega) hB_mem hB_ne
                have hM_idx := meander_index_add_of_split (a := 3) (b := n - 3) (n := n)
                  (by omega) A B M (by simpa [A, altFixedList, B] using hub)
                  (by simpa [A, altFixedList, B] using hlb)
                have hA_idx := meander_index_add_of_split (a := 3) (b := n - 3) (n := n)
                  (by omega) A (altInv B) (altInv M)
                  (by simp [A, altFixedList, hub, hlb, altInvList, B])
                  (by simp [A, altFixedList, hub, hlb, altInvList, B])
                rw [hM_idx, hA_idx, pow_add, pow_add, hih]
                ring
            · have hsw := neg_one_pow_meanderIndex_one_one (altInv M).swap M.swap
                (Meander.hasPartsIn_swap_iff.mpr (altInv_hasPartsIn hparts)) (d :: l')
                (by simp [hub, hlb, altInvList]) (by simp [hlb])
                (by ext1; simp [hub, hlb, altInvList])
              simp only [Meander.meanderIndex_swap] at hsw
              linarith
      · have h := neg_one_pow_meanderIndex_one_one (altInv M) M (altInv_hasPartsIn hparts)
          (b :: u') (by simp [hub, altInvList]) hub (by ext1; simp [hub, altInvList])
        linarith

/-! ### Theorem 7.1: Alternating sum of `a_{n,k}^{\{1, 2\}}` -/

private lemma alternatingSum_eq_sum_restrictedMeanders {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, (-1 : ℤ) ^ k * (meanderCount {1, 2} n k : ℤ) =
      ∑ M ∈ restrictedMeanders {1, 2} n, (-1 : ℤ) ^ M.meanderIndex := by
  classical
  have hmaps : Set.MapsTo (fun M : Meander n ↦ M.meanderIndex)
      ↑(restrictedMeanders {1, 2} n) ↑(Finset.Icc 1 n) := fun M _ ↦ by
    simp only [Finset.mem_coe, Finset.mem_Icc]
    exact ⟨M.one_le_meanderIndex hn, M.meanderIndex_le⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun M : Meander n ↦ (-1 : ℤ) ^ M.meanderIndex)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hcongr : ∑ M ∈ (restrictedMeanders {1, 2} n).filter (fun M ↦ M.meanderIndex = k),
      (-1 : ℤ) ^ M.meanderIndex =
      ∑ _M ∈ (restrictedMeanders {1, 2} n).filter (fun M ↦ M.meanderIndex = k), (-1 : ℤ) ^ k :=
    Finset.sum_congr rfl fun M hM ↦ by rw [(Finset.mem_filter.mp hM).2]
  rw [hcongr, Finset.sum_const, nsmul_eq_mul, meanderCount_def, mul_comm]

/-- Theorem 7.1 (`lines 1657–1666`): for `n ≥ 1`,
`\sum_{k=1}^n (-1)^k a_{n,k}^{\{1,2\}}` equals `0` if `n ≡ 2, 5 (mod 6)`, `1` if `n ≡ 0, 4 (mod 6)`,
and `-1` if `n ≡ 1, 3 (mod 6)`. -/
theorem alternatingSum_one_two {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, (-1 : ℤ) ^ k * (meanderCount {1, 2} n k : ℤ) =
      if n % 6 = 2 ∨ n % 6 = 5 then 0
      else if n % 6 = 0 ∨ n % 6 = 4 then 1
      else -1 := by
  rw [alternatingSum_eq_sum_restrictedMeanders hn]
  set S : ℤ := ∑ M ∈ restrictedMeanders {1, 2} n, (-1 : ℤ) ^ M.meanderIndex
  have hS_inv : ∑ M ∈ restrictedMeanders {1, 2} n, (-1 : ℤ) ^ (altInv M).meanderIndex = S := by
    refine Finset.sum_bij (fun M _ ↦ altInv M)
      (fun M hM ↦
        mem_restrictedMeanders_iff.mpr (altInv_hasPartsIn (mem_restrictedMeanders_iff.mp hM)))
      (fun M₁ _ M₂ _ heq ↦ by simpa using congr_arg altInv heq)
      (fun M hM ↦ ⟨altInv M,
        mem_restrictedMeanders_iff.mpr (altInv_hasPartsIn (mem_restrictedMeanders_iff.mp hM)),
        altInv_involutive M⟩)
      (fun _ _ ↦ rfl)
  have h2S : 2 * S =
      ∑ M ∈ restrictedMeanders {1, 2} n,
        ((-1 : ℤ) ^ M.meanderIndex + (-1 : ℤ) ^ (altInv M).meanderIndex) := by
    rw [Finset.sum_add_distrib, hS_inv, two_mul]
  have hS_val : S = if n % 3 = 2 then 0 else (-1 : ℤ) ^ n := by
    by_cases hn3 : n % 3 = 2
    · have hzero : 2 * S = 0 := by
        rw [h2S]
        refine Finset.sum_eq_zero fun M hM ↦ ?_
        rw [neg_one_pow_meanderIndex_altInv hM (altInv_ne_self_of_mod_three_eq_two hn3 hM)]
        ring
      simp [hn3]; omega
    · have hsing : 2 * S = 2 * (-1 : ℤ) ^ n := by
        rw [h2S]
        rw [Finset.sum_eq_single (altFixedMeander n hn3)
          (fun M hM hne ↦ by
            have hne_inv : altInv M ≠ M := fun heq ↦
              hne ((altInv_eq_self_iff_eq_altFixedMeander hn3 hM).mp heq)
            rw [neg_one_pow_meanderIndex_altInv hM hne_inv]
            ring)
          (fun hnot ↦ absurd (altFixedMeander_mem hn3) hnot)]
        rw [(altInv_eq_self_iff_eq_altFixedMeander hn3 (altFixedMeander_mem hn3)).mpr rfl,
          meanderIndex_altFixedMeander n hn3]
        ring
      simp [hn3]; omega
  rw [hS_val]
  have hpow : (-1 : ℤ) ^ n = (-1 : ℤ) ^ (n % 6) := by
    have hdiv : n = 6 * (n / 6) + n % 6 := (Nat.div_add_mod n 6).symm
    conv_lhs => rw [hdiv, pow_add, pow_mul]
    have h6 : (-1 : ℤ) ^ 6 = 1 := by decide
    rw [h6, one_pow, one_mul]
  have h3_of_6 : n % 3 = (n % 6) % 3 := by omega
  rcases (by omega :
      n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5) with
    h6 | h6 | h6 | h6 | h6 | h6 <;> simp [hpow, h3_of_6, h6]

end Papers.arxiv_2512_05890
end
