module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jennifer Elder, Pamela E. Harris, Lybitina
   Koene, Ilana Lavene, Lucy Martinez, Molly Oldham, "Pullback parking functions",
   arXiv:2503.17256v1, https://arxiv.org/abs/2503.17256 (American Journal of Combinatorics 4
   (2025), 1-22, DOI: https://doi.org/10.63151/amjc.v4i.21). Original paper copyright (c) 2025 The
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Perm
public import Papers.arxiv_2503_17256.CountingPermutations

/-!
# Classical Outcome Permutations and Suffix-Length Enumeration

This module formalizes the classical `m = n` outcome-permutation map
`\mathcal{O}(α) ∈ mathfrak{S}_n`, suffix run lengths `\mathcal{L}(σ_i)`, classical outcome fiber
enumeration, and the permutation-sum formula for `(n + 1) ^ (n - 1)` from Section 2 of Elder et al.
(`arXiv:2503.17256v1`) under standard Lean axioms, together with the two length-`8` benchmark
outcome examples.

## Main declarations

* `Papers.arxiv_2503_17256.classicalOutcome`: outcome permutation `Equiv.Perm (Fin n)` of a
  classical parking function `α : Fin n → Fin n`.
* `Papers.arxiv_2503_17256.longestLeSuffixLen`,
  `Papers.arxiv_2503_17256.longestLeSuffixLen_eq_lookLeft_add_one`: length `\mathcal{L}(σ_i)` of
  the longest suffix ending at `i` bounded above by `σ_i`.
* `Papers.arxiv_2503_17256.card_classicalOutcome_fiber`,
  `Papers.arxiv_2503_17256.card_classicalPF_self_eq_sum_perm`,
  `Papers.arxiv_2503_17256.sum_prod_longestLeSuffixLen`: fiber cardinality
  `∏ i, longestLeSuffixLen σ i` and permutation-sum enumeration of `classicalPF n n`.
* `Papers.arxiv_2503_17256.classicalOutcome_example1`,
  `Papers.arxiv_2503_17256.classicalOutcome_example2`: length-`8` benchmark outcome examples.

## Source correspondence

* `arXiv:2503.17256v1`, Section 2: `\label{def:outcome}`, length-`8` outcome examples, and the
  permutation-sum corollary for `|PF_n| = (n + 1)^{n - 1}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_17256

/-! ### Classical `m = n` outcome permutations and suffix-length formula -/

/-- Whenever `α : Fin n → Fin n` is a classical parking function, its parked position map is
injective. -/
theorem injective_get_classicalPositions {n : ℕ} {α : Fin n → Fin n}
    (hα : IsClassicalPF α) : Function.Injective ((classicalPositions α).get hα) := by
  let pos := (classicalPositions α).get hα
  have hget : classicalPositions α = some pos := (Option.some_get hα).symm
  rw [classicalPositions_eq_pullbackPositions] at hget
  exact injective_of_pullbackPositions_eq_some hget

/-- Computable outcome permutation `\mathcal{O}(α) ∈ mathfrak{S}_n` of a classical parking function
`α : Fin n → Fin n`, mapping each spot `i : Fin n` to the car `c : Fin n` that parked in spot
`i`. -/
def classicalOutcome {n : ℕ} (α : Fin n → Fin n) (hα : IsClassicalPF α) : Equiv.Perm (Fin n) :=
  let pos := (classicalPositions α).get hα
  have hinj : Function.Injective pos := injective_get_classicalPositions hα
  have hsurj : Function.Surjective pos := Finite.surjective_of_injective hinj
  { toFun := fun i ↦
      let cars := Finset.univ.filter fun c : Fin n ↦ pos c = i
      have hne : cars.Nonempty :=
        let ⟨c, hc⟩ := hsurj i; ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc⟩⟩
      cars.min' hne
    invFun := pos
    left_inv := fun i ↦ by
      let cars := Finset.univ.filter fun c : Fin n ↦ pos c = i
      have hne : cars.Nonempty :=
        let ⟨c, hc⟩ := hsurj i; ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc⟩⟩
      exact (Finset.mem_filter.mp (Finset.min'_mem cars hne)).2
    right_inv := fun c ↦ by
      let cars := Finset.univ.filter fun d : Fin n ↦ pos d = pos c
      have hne : cars.Nonempty := ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, rfl⟩⟩
      exact hinj (Finset.mem_filter.mp (Finset.min'_mem cars hne)).2 }

@[simp, grind =]
theorem classicalOutcome_symm_apply {n : ℕ} (α : Fin n → Fin n) (hα : IsClassicalPF α)
    (c : Fin n) : (classicalOutcome α hα).symm c = (classicalPositions α).get hα c :=
  rfl

/-- `classicalOutcome α hα i = c` if and only if car `c` parked in spot `i`. -/
theorem classicalOutcome_apply_eq_iff {n : ℕ} {α : Fin n → Fin n} (hα : IsClassicalPF α)
    (i c : Fin n) : classicalOutcome α hα i = c ↔ (classicalPositions α).get hα c = i := by
  rw [← (classicalOutcome α hα).eq_symm_apply, classicalOutcome_symm_apply, eq_comm]

/-- `classicalOutcome α hα = σ` if and only if
`classicalPositions α = some (σ.symm : Fin n → Fin n)`. -/
theorem classicalOutcome_eq_iff {n : ℕ} {α : Fin n → Fin n} (hα : IsClassicalPF α)
    (σ : Equiv.Perm (Fin n)) :
    classicalOutcome α hα = σ ↔ classicalPositions α = some (σ.symm : Fin n → Fin n) := by
  constructor
  · rintro rfl
    exact (Option.some_get hα).symm
  · intro hp
    have hget : (classicalPositions α).get hα = σ.symm :=
      Option.some.inj ((Option.some_get hα).trans hp)
    refine Equiv.symm_bijective.injective ?_
    ext c
    exact congrArg Fin.val (congrFun hget c)

/-- Existence of a proof `hα` with `classicalOutcome α hα = σ` is equivalent to
`classicalPositions α = some (σ.symm : Fin n → Fin n)`. -/
theorem exists_classicalOutcome_eq_iff {n : ℕ} (α : Fin n → Fin n) (σ : Equiv.Perm (Fin n)) :
    (∃ hα : IsClassicalPF α, classicalOutcome α hα = σ) ↔
      classicalPositions α = some (σ.symm : Fin n → Fin n) := by
  constructor
  · rintro ⟨hα, hσ⟩
    exact (classicalOutcome_eq_iff hα σ).mp hσ
  · intro hp
    have hα : IsClassicalPF α := by rw [isClassicalPF_def, hp]; rfl
    exact ⟨hα, (classicalOutcome_eq_iff hα σ).mpr hp⟩

/-- Length `\mathcal{L}(σ_i)` of the longest contiguous subsequence `σ_j, σ_{j+1}, …, σ_i` ending
at `i` such that `σ t ≤ σ i` for all `j ≤ t ≤ i`. -/
def longestLeSuffixLen {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) : ℕ :=
  let valid := (Finset.Icc 1 ((i : ℕ) + 1)).filter fun len ↦
    ∀ t : Fin n, (i : ℕ) + 1 - len ≤ (t : ℕ) → (t : ℕ) ≤ (i : ℕ) → σ t ≤ σ i
  have hne : valid.Nonempty := ⟨1, Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_add_left 1 _⟩, fun t hge hle ↦ by
      have hti : t = i := Fin.ext (by omega)
      rw [hti]⟩⟩
  valid.max' hne

/-- Definitional unfolding of `longestLeSuffixLen`. -/
theorem longestLeSuffixLen_def {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    longestLeSuffixLen σ i =
      let valid := (Finset.Icc 1 ((i : ℕ) + 1)).filter fun len ↦
        ∀ t : Fin n, (i : ℕ) + 1 - len ≤ (t : ℕ) → (t : ℕ) ≤ (i : ℕ) → σ t ≤ σ i
      valid.max' ⟨1, Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_add_left 1 _⟩, fun t hge hle ↦ by
          have hti : t = i := Fin.ext (by omega)
          rw [hti]⟩⟩ :=
  rfl

/-- For `1 ≤ len`, `len ≤ longestLeSuffixLen σ i` if and only if `len ≤ i + 1` and `σ t ≤ σ i` on
the suffix `[i + 1 - len, i]`. -/
theorem le_longestLeSuffixLen_iff {n : ℕ} {σ : Equiv.Perm (Fin n)} {i : Fin n} {len : ℕ}
    (hlen : 1 ≤ len) :
    len ≤ longestLeSuffixLen σ i ↔
      len ≤ (i : ℕ) + 1 ∧
        ∀ t : Fin n, (i : ℕ) + 1 - len ≤ (t : ℕ) → (t : ℕ) ≤ (i : ℕ) → σ t ≤ σ i := by
  rw [longestLeSuffixLen_def]
  let valid := (Finset.Icc 1 ((i : ℕ) + 1)).filter fun l ↦
    ∀ t : Fin n, (i : ℕ) + 1 - l ≤ (t : ℕ) → (t : ℕ) ≤ (i : ℕ) → σ t ≤ σ i
  have hne : valid.Nonempty := ⟨1, Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_add_left 1 _⟩, fun t hge hle ↦ by
      have hti : t = i := Fin.ext (by omega)
      rw [hti]⟩⟩
  change len ≤ valid.max' hne ↔ _
  have hmax := Finset.mem_filter.mp (Finset.max'_mem valid hne)
  have hle_max : valid.max' hne ≤ (i : ℕ) + 1 := (Finset.mem_Icc.mp hmax.1).2
  constructor
  · intro h
    exact ⟨by omega, fun t hge hle ↦ hmax.2 t (by omega) hle⟩
  · rintro ⟨hle, hall⟩
    exact Finset.le_max' valid len
      (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hlen, hle⟩, hall⟩)

/-- Relation between `longestLeSuffixLen σ i` and `lookLeft` on the outcome vector
`fun t ↦ (σ t).succ`. -/
theorem longestLeSuffixLen_eq_lookLeft_add_one {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    longestLeSuffixLen σ i = lookLeft (fun t ↦ (σ t).succ) i + 1 := by
  have hge1 : 1 ≤ longestLeSuffixLen σ i :=
    (le_longestLeSuffixLen_iff le_rfl).mpr ⟨Nat.le_add_left 1 _, fun t hge hle ↦ by
      have hti : t = i := Fin.ext (by omega)
      rw [hti]⟩
  refine le_antisymm ?_ ?_
  · obtain ⟨hle, hall⟩ := (le_longestLeSuffixLen_iff hge1).mp le_rfl
    have hx : longestLeSuffixLen σ i - 1 ≤ lookLeft (fun t ↦ (σ t).succ) i := by
      refine le_lookLeft_iff.mpr ⟨by omega, fun t hge hlt ↦ ?_⟩
      rw [mem_priorOccupied]
      have hle_σ : σ t ≤ σ i := hall t (by omega) (le_of_lt hlt)
      have hne_σ : σ t ≠ σ i := fun h ↦ Nat.ne_of_lt hlt (congrArg Fin.val (σ.injective h))
      exact ⟨Nat.succ_pos _, Fin.succ_lt_succ_iff.mpr (lt_of_le_of_ne hle_σ hne_σ)⟩
    omega
  · refine (le_longestLeSuffixLen_iff (Nat.le_add_left 1 _)).mpr ⟨?_, fun t hge hle ↦ ?_⟩
    · have h := lookLeft_le (fun t ↦ (σ t).succ) i; omega
    · rcases eq_or_lt_of_le hle with heq | hlt
      · have hti : t = i := Fin.ext heq
        rw [hti]
      · have hmem := (le_lookLeft_iff.mp (le_refl (lookLeft (fun t ↦ (σ t).succ) i))).2 t
          (by omega) hlt
        rw [mem_priorOccupied] at hmem
        exact le_of_lt (Fin.succ_lt_succ_iff.mp hmem.2)

private lemma outcomeOfPos_perm_symm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    outcomeOfPos σ.symm.toEmbedding = fun i ↦ (σ i).succ := by
  funext i
  exact (outcomeOfPos_eq_succ_iff σ.symm.toEmbedding i (σ i)).mpr (σ.symm_apply_apply i)

private lemma mem_parkingOutcomes_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (fun i ↦ (σ i).succ) ∈ parkingOutcomes n n := by
  rw [← outcomeOfPos_perm_symm σ, mem_parkingOutcomes]
  exact isParkingOutcome_outcomeOfPos _

/-- The classical outcome fiber of `σ : Equiv.Perm (Fin n)` coincides with
`outcomeFiber n n 0 (n - 1) (fun i ↦ (σ i).succ)`. -/
theorem classicalOutcome_fiber_eq_outcomeFiber {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ((classicalPF n n).filter fun α ↦ ∃ hα : IsClassicalPF α, classicalOutcome α hα = σ) =
      outcomeFiber n n 0 (n - 1) (fun i ↦ (σ i).succ) := by
  ext α
  rw [Finset.mem_filter, mem_classicalPF, exists_classicalOutcome_eq_iff,
    classicalPositions_eq_pullbackPositions, mem_outcomeFiber, ← outcomeOfPos_perm_symm σ]
  constructor
  · rintro ⟨_, hp⟩
    exact pullbackOutcome_eq_some_outcomeOfPos hp
  · intro hout
    have hpf : IsPullbackPF 0 (n - 1) α := by
      rw [← pullbackOutcome_isSome_iff, hout]; rfl
    obtain ⟨pos, hp⟩ := isPullbackPF_iff.mp hpf
    rw [pullbackOutcome_eq_some_outcomeOfPos hp, Option.some.injEq] at hout
    have hemb : (⟨pos, injective_of_pullbackPositions_eq_some hp⟩ : Fin n ↪ Fin n) =
        σ.symm.toEmbedding := by
      refine (parkingOutcomesEquivEmbedding n n).symm.injective ?_
      exact Subtype.ext hout
    have hpos_eq : pos = (σ.symm : Fin n → Fin n) :=
      funext fun c ↦ congrArg (fun e : Fin n ↪ Fin n ↦ e c) hemb
    refine ⟨(isClassicalPF_iff_isPullbackPF α).mpr hpf, ?_⟩
    rwa [← hpos_eq]

/-- **Classical outcome fiber cardinality**: for any permutation `σ : Equiv.Perm (Fin n)`, the
number of classical parking functions of length `n` with outcome `σ` equals
`∏ i : Fin n, longestLeSuffixLen σ i`. -/
theorem card_classicalOutcome_fiber {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ((classicalPF n n).filter fun α ↦ ∃ hα : IsClassicalPF α, classicalOutcome α hα = σ).card =
      ∏ i : Fin n, longestLeSuffixLen σ i := by
  rw [classicalOutcome_fiber_eq_outcomeFiber,
    card_outcomeFiber 0 (n - 1) (mem_parkingOutcomes_perm σ)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [backPrefCount_eq_min, min_zero, zero_add, fwdPrefCount_eq_nat,
    longestLeSuffixLen_eq_lookLeft_add_one]
  have hne0 : (((σ i).succ : Fin (n + 1)) : ℕ) ≠ 0 := Nat.succ_ne_zero _
  have hL_le_i : lookLeft (fun t ↦ (σ t).succ) i ≤ (i : ℕ) := lookLeft_le _ i
  have hi_le : (i : ℕ) ≤ n - 1 := by omega
  simp only [hne0, ↓reduceIte]
  split_ifs with hL0 hLi <;> omega

/-- **Counting classical parking functions through permutations**: `|PF_n|` equals the sum over
`σ ∈ mathfrak{S}_n` of `∏ i, longestLeSuffixLen σ i`. -/
theorem card_classicalPF_self_eq_sum_perm (n : ℕ) :
    (classicalPF n n).card =
      ∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, longestLeSuffixLen σ i := by
  have hbiU : (Finset.univ : Finset (Equiv.Perm (Fin n))).biUnion
      (fun σ ↦ (classicalPF n n).filter fun α ↦
        ∃ hα : IsClassicalPF α, classicalOutcome α hα = σ) = classicalPF n n := by
    ext α
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, mem_classicalPF]
    exact ⟨fun ⟨_, hα, _⟩ ↦ hα, fun hα ↦ ⟨classicalOutcome α hα, hα, hα, rfl⟩⟩
  rw [← hbiU, Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun σ _ ↦ card_classicalOutcome_fiber σ
  · intro σ₁ _ σ₂ _ hne
    refine Finset.disjoint_left.mpr fun α h₁ h₂ ↦ ?_
    obtain ⟨_, hα₁, rfl⟩ := Finset.mem_filter.mp h₁
    obtain ⟨_, hα₂, heq⟩ := Finset.mem_filter.mp h₂
    cases Subsingleton.elim hα₁ hα₂
    exact hne heq

/-- **Permutation-sum identity for `(n + 1) ^ (n - 1)`**: summing `∏ i, longestLeSuffixLen σ i`
over all permutations `σ ∈ mathfrak{S}_n` yields `(n + 1) ^ (n - 1)`. -/
theorem sum_prod_longestLeSuffixLen (n : ℕ) :
    (∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, longestLeSuffixLen σ i) = (n + 1) ^ (n - 1) := by
  rw [← card_classicalPF_self_eq_sum_perm, classicalPF_self_eq_parkingFunctions,
    Combinatorics.card_parkingFunctions]

/-! ### Length-`8` benchmark examples -/

/-- First classical preference vector `(1, 1, 1, 2, 4, 4, 5, 7)` (zero-indexed
`![0, 0, 0, 1, 3, 3, 4, 6] : Fin 8 → Fin 8`). -/
def exampleClassicalPF1 : Fin 8 → Fin 8 :=
  ![0, 0, 0, 1, 3, 3, 4, 6]

/-- `exampleClassicalPF1` is a classical parking function of length `8`. -/
theorem isClassicalPF_example1 : IsClassicalPF exampleClassicalPF1 := by
  decide

/-- The outcome of `(1, 1, 1, 2, 4, 4, 5, 7)` is the identity permutation `12345678`. -/
theorem classicalOutcome_example1 :
    classicalOutcome exampleClassicalPF1 isClassicalPF_example1 = Equiv.refl (Fin 8) := by
  rw [classicalOutcome_eq_iff]
  decide

/-- Second classical preference vector `(7, 1, 5, 2, 4, 1, 4, 1)` (zero-indexed
`![6, 0, 4, 1, 3, 0, 3, 0] : Fin 8 → Fin 8`). -/
def exampleClassicalPF2 : Fin 8 → Fin 8 :=
  ![6, 0, 4, 1, 3, 0, 3, 0]

/-- `exampleClassicalPF2` is a classical parking function of length `8`. -/
theorem isClassicalPF_example2 : IsClassicalPF exampleClassicalPF2 := by
  decide

/-- The zero-indexed outcome of `(7, 1, 5, 2, 4, 1, 4, 1)` is `![1, 3, 5, 4, 2, 6, 0, 7]`
(one-indexed `24653718`). -/
theorem classicalOutcome_example2 :
    (classicalOutcome exampleClassicalPF2 isClassicalPF_example2 : Fin 8 → Fin 8) =
      ![1, 3, 5, 4, 2, 6, 0, 7] := by
  decide

end Papers.arxiv_2503_17256
