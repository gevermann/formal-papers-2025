module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Imre Bárány and Jeck Lim, "Balancing games on unbounded sets", arXiv:2512.03273 (2025-12-02),
https://arxiv.org/abs/2512.03273. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2512_03273.Determinacy
public import Papers.arxiv_2512_03273.MiddleLayerBall

/-!
# Special Balancing Game Setup and Hypercube Sum Identities (`arXiv:2512.03273`, Section 4)

This module formalizes the special balancing game `G(V, K_M)` from Sections 1 and 4 of Imre Bárány
and Jeck Lim, *"Balancing games on unbounded sets"* (`arXiv:2512.03273`), together with shared
cardinality, non-parallelism, coordinate-bound, and hypercube positive-sum identities used in
both Pusher's and Chooser's strategies.

## Main declarations

- `Papers.arxiv_2512_03273.cubePmInt`,
  `Papers.arxiv_2512_03273.cubePmVectors`,
  `Papers.arxiv_2512_03273.specialGameInt`,
  `Papers.arxiv_2512_03273.specialGameVectors`,
  `Papers.arxiv_2512_03273.coordUpperSet`.
- `Papers.arxiv_2512_03273.card_specialGameVectors`,
  `Papers.arxiv_2512_03273.sum_specialGameVectors_eq_single`,
  `Papers.arxiv_2512_03273.gravityCenter_specialGameVectors`,
  `Papers.arxiv_2512_03273.isNonParallel_specialGameVectors`.
- `Papers.arxiv_2512_03273.sum_sign_specialGameVectors_sdiff_middleLayer`,
  `Papers.arxiv_2512_03273.two_mul_sum_pos_specialGameVectors`.

## Source correspondence

Formalizes `V = {v ∈ {-1, 1}^n | v_1 = 1}`, `K_M = {x ∈ ℝ^n | ∀ i, x_i ≤ M}`,
`∑_{v ∈ V} v = 2^{n-1} e_1`, `r = ∑_{v ∈ V, v·1 > 0} v·1 = (n/2) C(n-1, n/2) + 2^{n-2}`, and
the off-middle-layer signed sum (`main.tex:152-158, 338-343, 360, 372-387, 513-514`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_03273

open Function Set Finset
open scoped Pointwise

/-! ### Special game sets `V`, `{-1, 1}^n`, and `K_M` -/

section Setup

/-- The integer hypercube `{-1, 1}^n` in `Fin n → ℤ`. -/
def cubePmInt (n : ℕ) : Finset (Fin n → ℤ) :=
  Fintype.piFinset fun _ : Fin n ↦ ({-1, 1} : Finset ℤ)

/-- Definitional unfolding of `cubePmInt`. -/
theorem cubePmInt_def (n : ℕ) :
    cubePmInt n = Fintype.piFinset fun _ : Fin n ↦ ({-1, 1} : Finset ℤ) := by rfl

/-- Membership characterization for `cubePmInt`. -/
@[simp, grind =]
theorem mem_cubePmInt_iff {n : ℕ} {v : Fin n → ℤ} :
    v ∈ cubePmInt n ↔ ∀ i, v i = 1 ∨ v i = -1 := by
  simp only [cubePmInt_def, Fintype.mem_piFinset, Finset.mem_insert, Finset.mem_singleton]
  exact forall_congr' fun _ ↦ or_comm

/-- The real hypercube `{-1, 1}^n` in `Fin n → ℝ`. -/
noncomputable def cubePmVectors (n : ℕ) : Finset (Fin n → ℝ) :=
  (cubePmInt n).map
    ⟨fun v i ↦ (v i : ℝ), fun _ _ h ↦ funext fun i ↦ Int.cast_injective (congrFun h i)⟩

/-- Definitional unfolding of `cubePmVectors`. -/
theorem cubePmVectors_def (n : ℕ) :
    cubePmVectors n = (cubePmInt n).map
      ⟨fun v i ↦ (v i : ℝ), fun _ _ h ↦ funext fun i ↦ Int.cast_injective (congrFun h i)⟩ := by
  rfl

/-- Membership characterization for `cubePmVectors`. -/
@[simp, grind =]
theorem mem_cubePmVectors_iff {n : ℕ} {v : Fin n → ℝ} :
    v ∈ cubePmVectors n ↔ ∀ i, v i = 1 ∨ v i = -1 := by
  classical
  simp only [cubePmVectors_def, Finset.mem_map, mem_cubePmInt_iff]
  constructor
  · rintro ⟨u, hu, huv⟩
    change (fun i ↦ (u i : ℝ)) = v at huv; subst huv
    intro i; rcases hu i with h | h <;> [left; right] <;> simp [h]
  · intro hv
    have hm1 : (-1 : ℝ) ≠ 1 := by norm_num
    refine ⟨fun i ↦ if v i = 1 then 1 else -1, fun i ↦ by dsimp only; split_ifs <;> simp, ?_⟩
    ext i; change ((if v i = 1 then (1 : ℤ) else -1 : ℤ) : ℝ) = v i
    rcases hv i with h | h <;> simp [h, hm1]

/-- The integer generator set `V = {v ∈ {-1, 1}^n | v 0 = 1}` in `Fin n → ℤ`. -/
def specialGameInt (n : ℕ) : Finset (Fin n → ℤ) :=
  (cubePmInt n).filter fun v ↦ if h : 0 < n then v ⟨0, h⟩ = 1 else False

/-- Definitional unfolding of `specialGameInt`. -/
theorem specialGameInt_def (n : ℕ) :
    specialGameInt n =
      (cubePmInt n).filter fun v ↦ if h : 0 < n then v ⟨0, h⟩ = 1 else False := by rfl

/-- Membership characterization for `specialGameInt`. -/
@[simp, grind =]
theorem mem_specialGameInt_iff {n : ℕ} {v : Fin n → ℤ} :
    v ∈ specialGameInt n ↔ (∀ i, v i = 1 ∨ v i = -1) ∧ ∃ h : 0 < n, v ⟨0, h⟩ = 1 := by
  simp only [specialGameInt_def, Finset.mem_filter, mem_cubePmInt_iff]
  split_ifs with h
  · exact ⟨fun ⟨h1, h0⟩ ↦ ⟨h1, ⟨h, h0⟩⟩, fun ⟨h1, ⟨_, h0⟩⟩ ↦ ⟨h1, h0⟩⟩
  · simp [h]

/-- The generator set `V = {v ∈ {-1, 1}^n | v 0 = 1}` of the special game `G(V, K_M)`. -/
noncomputable def specialGameVectors (n : ℕ) : Finset (Fin n → ℝ) :=
  (specialGameInt n).map
    ⟨fun v i ↦ (v i : ℝ), fun _ _ h ↦ funext fun i ↦ Int.cast_injective (congrFun h i)⟩

/-- Definitional unfolding of `specialGameVectors`. -/
theorem specialGameVectors_def (n : ℕ) :
    specialGameVectors n = (specialGameInt n).map
      ⟨fun v i ↦ (v i : ℝ), fun _ _ h ↦ funext fun i ↦ Int.cast_injective (congrFun h i)⟩ := by
  rfl

/-- Membership characterization for `specialGameVectors`. -/
@[simp, grind =]
theorem mem_specialGameVectors_iff {n : ℕ} {v : Fin n → ℝ} :
    v ∈ specialGameVectors n ↔ (∀ i, v i = 1 ∨ v i = -1) ∧ ∃ h : 0 < n, v ⟨0, h⟩ = 1 := by
  classical
  simp only [specialGameVectors_def, Finset.mem_map, mem_specialGameInt_iff]
  constructor
  · rintro ⟨u, ⟨hu1, ⟨h, hu0⟩⟩, huv⟩
    change (fun i ↦ (u i : ℝ)) = v at huv; subst huv
    refine ⟨fun i ↦ ?_, ⟨h, by simp [hu0]⟩⟩
    rcases hu1 i with hi | hi <;> [left; right] <;> simp [hi]
  · rintro ⟨hv1, ⟨h, hv0⟩⟩
    have hm1 : (-1 : ℝ) ≠ 1 := by norm_num
    refine ⟨fun i ↦ if v i = 1 then 1 else -1, ⟨fun i ↦ by dsimp only; split_ifs <;> simp,
      ⟨h, by simp [hv0]⟩⟩, ?_⟩
    ext i; change ((if v i = 1 then (1 : ℤ) else -1 : ℤ) : ℝ) = v i
    rcases hv1 i with hi | hi <;> simp [hi, hm1]

/-- Every middle-layer vector belongs to `specialGameVectors n`. -/
theorem middleLayerVectors_subset_specialGameVectors (n : ℕ) :
    middleLayerVectors n ⊆ specialGameVectors n := by
  intro v hv
  rcases mem_middleLayerVectors_iff.mp hv with ⟨h1, h0, _⟩
  exact mem_specialGameVectors_iff.mpr ⟨h1, h0⟩

/-- Every element of `specialGameVectors n` lies in `cubePmVectors n`. -/
theorem specialGameVectors_subset_cubePmVectors (n : ℕ) :
    specialGameVectors n ⊆ cubePmVectors n := by
  intro v hv
  exact mem_cubePmVectors_iff.mpr (mem_specialGameVectors_iff.mp hv).1

/-- For `0 < n`, `specialGameVectors n` and its negation image are disjoint. -/
theorem disjoint_specialGameVectors_neg {n : ℕ} (hn : 0 < n) :
    Disjoint (specialGameVectors n) ((specialGameVectors n).image Neg.neg) := by
  rw [Finset.disjoint_left]
  intro v hv hvn
  obtain ⟨u, hu, huv⟩ := Finset.mem_image.mp hvn
  have hv0 : v ⟨0, hn⟩ = 1 := (mem_specialGameVectors_iff.mp hv).2.choose_spec
  have hu0 : u ⟨0, hn⟩ = 1 := (mem_specialGameVectors_iff.mp hu).2.choose_spec
  rw [← huv, Pi.neg_apply, hu0] at hv0
  norm_num at hv0

/-- For `0 < n`, `cubePmVectors n` is the union of `specialGameVectors n` and
`-(specialGameVectors n)`. -/
theorem cubePmVectors_eq_union {n : ℕ} (hn : 0 < n) :
    cubePmVectors n = specialGameVectors n ∪ (specialGameVectors n).image Neg.neg := by
  ext v
  simp only [Finset.mem_union, Finset.mem_image, mem_cubePmVectors_iff, mem_specialGameVectors_iff]
  constructor
  · intro hv1
    rcases hv1 ⟨0, hn⟩ with h0 | h0
    · exact Or.inl ⟨hv1, ⟨hn, h0⟩⟩
    · refine Or.inr ⟨-v, ⟨fun i ↦ ?_, ⟨hn, by simp [h0]⟩⟩, neg_neg v⟩
      rcases hv1 i with hi | hi <;> [exact Or.inr (by simp [hi]); exact Or.inl (by simp [hi])]
  · rintro (⟨hv1, _⟩ | ⟨u, ⟨hu1, _⟩, rfl⟩)
    · exact hv1
    · intro i
      rcases hu1 i with hi | hi <;> [exact Or.inr (by simp [hi]); exact Or.inl (by simp [hi])]

/-- The halfspace orthant `K_M = {x : Fin n → ℝ | ∀ i, x i ≤ M}`. -/
def coordUpperSet (n : ℕ) (M : ℝ) : Set (Fin n → ℝ) :=
  {x : Fin n → ℝ | ∀ i : Fin n, x i ≤ M}

/-- Definitional unfolding of `coordUpperSet`. -/
theorem coordUpperSet_def (n : ℕ) (M : ℝ) :
    coordUpperSet n M = {x : Fin n → ℝ | ∀ i : Fin n, x i ≤ M} := by rfl

/-- Membership characterization for `coordUpperSet`. -/
@[simp, grind =]
theorem mem_coordUpperSet_iff {n : ℕ} {M : ℝ} {x : Fin n → ℝ} :
    x ∈ coordUpperSet n M ↔ ∀ i : Fin n, x i ≤ M := Iff.rfl

/-- `coordUpperSet n M` is convex. -/
theorem convex_coordUpperSet (n : ℕ) (M : ℝ) : Convex ℝ (coordUpperSet n M) := by
  intro x hx y hy a b ha hb hab i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  calc a * x i + b * y i ≤ a * M + b * M := by gcongr; exacts [hx i, hy i]
    _ = M := by rw [← add_mul, hab, one_mul]

/-- `coordUpperSet n M` is closed. -/
theorem isClosed_coordUpperSet (n : ℕ) (M : ℝ) : IsClosed (coordUpperSet n M) := by
  rw [show coordUpperSet n M = ⋂ i : Fin n, {x : Fin n → ℝ | x i ≤ M} by ext x; simp]
  exact isClosed_iInter fun i ↦ isClosed_le (continuous_apply i) continuous_const

end Setup

/-! ### Cardinality, coordinate sums, and non-parallelism of `specialGameVectors` -/

section StructureLemmas

/-- For `1 ≤ n`, `(specialGameVectors n).card = 2 ^ (n - 1)`. -/
theorem card_specialGameVectors {n : ℕ} (hn : 1 ≤ n) :
    (specialGameVectors n).card = 2 ^ (n - 1) := by
  classical
  let I : Finset (Fin n) := Finset.univ.erase ⟨0, by omega⟩
  have hI : I.card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
  rw [← hI, ← Finset.card_powerset]
  refine Finset.card_bij (fun v _ ↦ Finset.univ.filter fun i : Fin n ↦ v i = -1) ?_ ?_ ?_
  · intro v hv
    rcases mem_specialGameVectors_iff.mp hv with ⟨_, ⟨_, hv0⟩⟩
    rw [Finset.mem_powerset]
    intro i hi
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    intro h0
    have hi' : v ⟨0, by omega⟩ = -1 := by simpa [h0] using (Finset.mem_filter.mp hi).2
    rw [hv0] at hi'; norm_num at hi'
  · intro v₁ hv₁ v₂ hv₂ hEq
    have h1 := (mem_specialGameVectors_iff.mp hv₁).1
    have h2 := (mem_specialGameVectors_iff.mp hv₂).1
    ext i
    have hm : (i ∈ Finset.univ.filter fun j ↦ v₁ j = -1) ↔
        (i ∈ Finset.univ.filter fun j ↦ v₂ j = -1) := by rw [hEq]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
    rcases h1 i with a | a <;> rcases h2 i with b | b
    · exact a.trans b.symm
    · rw [a, b] at hm; norm_num at hm
    · rw [a, b] at hm; norm_num at hm
    · exact a.trans b.symm
  · intro S hS
    rw [Finset.mem_powerset] at hS
    have h0S : (⟨0, by omega⟩ : Fin n) ∉ S := fun h0s ↦ (Finset.mem_erase.mp (hS h0s)).1 rfl
    refine ⟨fun i ↦ if i ∈ S then -1 else 1, mem_specialGameVectors_iff.mpr
      ⟨fun i ↦ by split_ifs <;> simp, ⟨by omega, by simp [h0S]⟩⟩, ?_⟩
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hi : i ∈ S <;> simp [hi]; norm_num

/-- For `1 ≤ n`, `(∑ v ∈ specialGameVectors n, v) ⟨0, _⟩ = 2 ^ (n - 1)`. -/
theorem sum_specialGameVectors_zero {n : ℕ} (hn : 1 ≤ n) :
    (∑ v ∈ specialGameVectors n, v) ⟨0, by omega⟩ = (2 : ℝ) ^ (n - 1) := by
  rw [Finset.sum_apply, Finset.sum_congr rfl fun v hv ↦
      (mem_specialGameVectors_iff.mp hv).2.choose_spec,
    Finset.sum_const, card_specialGameVectors hn, nsmul_eq_mul, mul_one]
  push_cast; rfl

/-- For `2 ≤ n` and `i ≠ 0`, `(∑ v ∈ specialGameVectors n, v) i = 0`. -/
theorem sum_specialGameVectors_ne_zero {n : ℕ} (hn : 2 ≤ n) {i : Fin n}
    (hi : i ≠ ⟨0, by omega⟩) :
    (∑ v ∈ specialGameVectors n, v) i = 0 := by
  let flip : (Fin n → ℝ) → (Fin n → ℝ) := fun v k ↦ if k = i then -v k else v k
  have hflip_mem : ∀ {v : Fin n → ℝ}, v ∈ specialGameVectors n →
      flip v ∈ specialGameVectors n := by
    intro v hv
    rcases mem_specialGameVectors_iff.mp hv with ⟨hv1, ⟨h0, hv0⟩⟩
    refine mem_specialGameVectors_iff.mpr ⟨fun k ↦ ?_, ⟨h0, ?_⟩⟩
    · dsimp only [flip]; split_ifs
      · rcases hv1 k with h | h <;> [right; left] <;> simp [h]
      · exact hv1 k
    · simp [flip, hi.symm, hv0]
  have hflip_invol : ∀ v : Fin n → ℝ, flip (flip v) = v := fun v ↦ by
    ext k; dsimp only [flip]; split_ifs <;> simp
  have hneg : ∑ v ∈ specialGameVectors n, v i = ∑ v ∈ specialGameVectors n, -v i := by
    refine Finset.sum_bij (fun v _ ↦ flip v) (fun _ hv ↦ hflip_mem hv)
      (fun v₁ _ v₂ _ h ↦ by simpa [hflip_invol] using congrArg flip h)
      (fun v hv ↦ ⟨flip v, hflip_mem hv, hflip_invol v⟩) (fun v _ ↦ by simp [flip])
  rw [Finset.sum_apply]
  rw [Finset.sum_neg_distrib] at hneg
  linarith

/-- For `1 ≤ n`, `∑ v ∈ specialGameVectors n, v = (2 ^ (n - 1) : ℝ) • Pi.single ⟨0, _⟩ 1`. -/
theorem sum_specialGameVectors_eq_single {n : ℕ} (hn : 1 ≤ n) :
    ∑ v ∈ specialGameVectors n, v =
      (2 : ℝ) ^ (n - 1) • (Pi.single ⟨0, by omega⟩ (1 : ℝ) : Fin n → ℝ) := by
  ext i
  simp only [Pi.smul_apply, smul_eq_mul]
  by_cases hi : i = ⟨0, by omega⟩
  · subst hi; rw [sum_specialGameVectors_zero hn, Pi.single_eq_same, mul_one]
  · have hn2 : 2 ≤ n := by
      by_contra hlt
      have hn1 : n = 1 := by omega
      subst hn1; exact hi (Fin.eq_zero i)
    rw [sum_specialGameVectors_ne_zero hn2 hi, Pi.single_eq_of_ne hi 1, mul_zero]

/-- For `2 ≤ n`, the center of gravity `gravityCenter (specialGameVectors n)` equals
`(2 ^ (n - 2) : ℝ) • Pi.single ⟨0, _⟩ 1`. -/
theorem gravityCenter_specialGameVectors {n : ℕ} (hn : 2 ≤ n) :
    gravityCenter (specialGameVectors n) =
      (2 : ℝ) ^ (n - 2) • (Pi.single ⟨0, by omega⟩ (1 : ℝ) : Fin n → ℝ) := by
  rw [gravityCenter_def, sum_specialGameVectors_eq_single (by omega), smul_smul]
  congr 1
  have hpow : (2 : ℝ) ^ (n - 1) = 2 * (2 : ℝ) ^ (n - 2) := by
    rw [← pow_succ', show n - 2 + 1 = n - 1 by omega]
  rw [hpow]; ring

/-- For `2 ≤ n` and `i ≠ 0`, `2 ^ (n - 2)` vectors in `specialGameVectors n` have `v i = 1`,
and their sum has `i`-th coordinate `2 ^ (n - 2)`. -/
theorem card_specialGameVectors_filter_coord_eq_one {n : ℕ} (hn : 2 ≤ n) {i : Fin n}
    (hi : i ≠ ⟨0, by omega⟩) :
    ((specialGameVectors n).filter (fun v ↦ v i = 1)).card = 2 ^ (n - 2) := by
  let flip : (Fin n → ℝ) → (Fin n → ℝ) := fun v k ↦ if k = i then -v k else v k
  have hflip_mem : ∀ {v : Fin n → ℝ}, v ∈ specialGameVectors n →
      flip v ∈ specialGameVectors n := by
    intro v hv
    rcases mem_specialGameVectors_iff.mp hv with ⟨hv1, ⟨h0, hv0⟩⟩
    refine mem_specialGameVectors_iff.mpr ⟨fun k ↦ ?_, ⟨h0, ?_⟩⟩
    · dsimp only [flip]; split_ifs
      · rcases hv1 k with h | h <;> [right; left] <;> simp [h]
      · exact hv1 k
    · simp [flip, hi.symm, hv0]
  have hflip_invol : ∀ v : Fin n → ℝ, flip (flip v) = v := fun v ↦ by
    ext k; dsimp only [flip]; split_ifs <;> simp
  let S₁ := (specialGameVectors n).filter (fun v ↦ v i = 1)
  let S₂ := (specialGameVectors n).filter (fun v ↦ ¬ v i = 1)
  have hcard_eq : S₁.card = S₂.card := by
    refine Finset.card_bij (fun v _ ↦ flip v) ?_
      (fun v₁ _ v₂ _ h ↦ by simpa [hflip_invol] using congrArg flip h) ?_
    · intro v hv
      rw [Finset.mem_filter] at hv ⊢
      refine ⟨hflip_mem hv.1, ?_⟩
      simp only [flip, ↓reduceIte, hv.2]; norm_num
    · intro v hv
      rw [Finset.mem_filter] at hv
      have hvm1 : v i = -1 := ((mem_specialGameVectors_iff.mp hv.1).1 i).resolve_left hv.2
      refine ⟨flip v, Finset.mem_filter.mpr ⟨hflip_mem hv.1, ?_⟩, hflip_invol v⟩
      simp [flip, hvm1]
  have htot := Finset.card_filter_add_card_filter_not (s := specialGameVectors n)
    (p := fun v ↦ v i = 1)
  change S₁.card + S₂.card = (specialGameVectors n).card at htot
  rw [← hcard_eq, card_specialGameVectors (by omega),
    show 2 ^ (n - 1) = 2 * 2 ^ (n - 2) by
      rw [← pow_succ', show n - 2 + 1 = n - 1 by omega], ← two_mul] at htot
  exact Nat.eq_of_mul_eq_mul_left (by decide) htot

/-- For `2 ≤ n`, `specialGameVectors n` satisfies `IsNonParallel`. -/
theorem isNonParallel_specialGameVectors {n : ℕ} (hn : 2 ≤ n) :
    IsNonParallel (specialGameVectors n : Set (Fin n → ℝ)) := by
  refine isNonParallel_iff.mpr ⟨Finset.finite_toSet _, fun u hu v hv huv ↦ ?_⟩
  rw [Finset.mem_coe, mem_specialGameVectors_iff] at hu hv
  have hi : ∃ i : Fin n, u i ≠ v i := by
    by_contra hall; push Not at hall; exact huv (funext hall)
  obtain ⟨i, hi⟩ := hi
  rw [LinearIndependent.pair_iff]
  intro c d hcd
  have h0 : c + d = 0 := by
    have h := congrFun hcd ⟨0, by omega⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      hu.2.choose_spec, hv.2.choose_spec, mul_one] at h
    exact h
  have hci := congrFun hcd i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hci
  rcases hu.1 i with hui | hui <;> rcases hv.1 i with hvi | hvi
  · exact absurd (hui.trans hvi.symm) hi
  · rw [hui, hvi] at hci; exact ⟨by linarith, by linarith⟩
  · rw [hui, hvi] at hci; exact ⟨by linarith, by linarith⟩
  · exact absurd (hui.trans hvi.symm) hi

end StructureLemmas

/-! ### Positive hypercube sum identity and consequences -/

section PositiveHypercubeSum

private lemma sum_ite_pm_one_int {n : ℕ} (s : Finset (Fin n)) (c₁ c₂ : ℤ) :
    (∑ i : Fin n, if i ∈ s then c₁ else c₂) =
      (s.card : ℤ) * c₁ + ((n - s.card : ℕ) : ℤ) * c₂ := by
  classical
  have hf1 : Finset.univ.filter (fun i : Fin n ↦ i ∈ s) = s := by ext; simp
  have hcf := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (p := fun i ↦ i ∈ s)
  rw [hf1, Finset.card_fin] at hcf
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n)) (· ∈ s),
    Finset.sum_congr hf1 (fun _ h ↦ ite_eq_left_iff.mpr fun hn ↦ absurd h hn),
    Finset.sum_congr rfl (fun _ h ↦ ite_eq_right_iff.mpr fun hp ↦
      absurd hp (Finset.mem_filter.mp h).2),
    Finset.sum_const, Finset.sum_const, show (Finset.univ.filter (fun i : Fin n ↦ i ∉ s)).card =
      n - s.card by omega, nsmul_eq_mul, nsmul_eq_mul]

private lemma sum_pos_cubePmInt_coord_zero {n : ℕ} (hn : 1 ≤ n) :
    (∑ u ∈ (cubePmInt n).filter (fun u ↦ 0 < ∑ k, u k), u) ⟨0, hn⟩ =
      (Nat.choose (n - 1) (n / 2) : ℤ) := by
  classical
  let W := (cubePmInt n).filter (fun u ↦ 0 < ∑ k, u k)
  let Wp := W.filter (fun u ↦ u ⟨0, hn⟩ = 1)
  let Wm := W.filter (fun u ↦ ¬ u ⟨0, hn⟩ = 1)
  have hsplit : (∑ u ∈ W, u ⟨0, hn⟩) =
      (∑ u ∈ Wp, u ⟨0, hn⟩) + ∑ u ∈ Wm, u ⟨0, hn⟩ :=
    (Finset.sum_filter_add_sum_filter_not W (fun u ↦ u ⟨0, hn⟩ = 1) (fun u ↦ u ⟨0, hn⟩)).symm
  have hWp_sum : ∑ u ∈ Wp, u ⟨0, hn⟩ = (Wp.card : ℤ) := by
    rw [Finset.sum_congr rfl fun u hu ↦ (Finset.mem_filter.mp hu).2, Finset.sum_const,
      nsmul_eq_mul, mul_one]
  have hWm_sum : ∑ u ∈ Wm, u ⟨0, hn⟩ = -(Wm.card : ℤ) := by
    calc ∑ u ∈ Wm, u ⟨0, hn⟩ = ∑ _ ∈ Wm, (-1 : ℤ) :=
          Finset.sum_congr rfl fun u hu ↦ by
            have hm := Finset.mem_filter.mp hu
            have hu1 := (mem_cubePmInt_iff.mp (Finset.mem_filter.mp hm.1).1) ⟨0, hn⟩
            exact hu1.resolve_left hm.2
      _ = -(Wm.card : ℤ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  let flip0 : (Fin n → ℤ) → (Fin n → ℤ) := fun u k ↦ if k = ⟨0, hn⟩ then -u k else u k
  have hflip0_invol : ∀ u : Fin n → ℤ, flip0 (flip0 u) = u := fun u ↦ by
    ext k; dsimp only [flip0]; split_ifs <;> simp
  have hflip0_cube : ∀ {u : Fin n → ℤ}, u ∈ cubePmInt n → flip0 u ∈ cubePmInt n := fun hu ↦
    mem_cubePmInt_iff.mpr fun k ↦ by
      dsimp only [flip0]; split_ifs
      · rcases mem_cubePmInt_iff.mp hu k with h | h <;> [right; left] <;> simp [h]
      · exact mem_cubePmInt_iff.mp hu k
  have hsum_flip : ∀ {u : Fin n → ℤ}, u ⟨0, hn⟩ = -1 →
      ∑ k, flip0 u k = (∑ k, u k) + 2 := fun {u} hu0 ↦ by
    rw [← Finset.add_sum_erase Finset.univ (flip0 u) (Finset.mem_univ ⟨0, hn⟩),
      ← Finset.add_sum_erase Finset.univ u (Finset.mem_univ ⟨0, hn⟩)]
    have hrest : ∑ k ∈ Finset.univ.erase ⟨0, hn⟩, flip0 u k =
        ∑ k ∈ Finset.univ.erase ⟨0, hn⟩, u k :=
      Finset.sum_congr rfl fun k hk ↦ by
        simp [flip0, (Finset.mem_erase.mp hk).1]
    have h0' : flip0 u ⟨0, hn⟩ = 1 := by simp [flip0, hu0]
    rw [hrest, h0', hu0]; ring
  let WpGt := Wp.filter (fun u ↦ 2 < ∑ k, u k)
  let WpEq := Wp.filter (fun u ↦ ¬ 2 < ∑ k, u k)
  have hWp_split : Wp.card = WpGt.card + WpEq.card :=
    (Finset.card_filter_add_card_filter_not (s := Wp) (p := fun u ↦ 2 < ∑ k, u k)).symm
  have hWm_eq_WpGt : Wm.card = WpGt.card := by
    refine Finset.card_bij (fun u _ ↦ flip0 u) ?_
      (fun u₁ _ u₂ _ h ↦ by simpa [hflip0_invol] using congrArg flip0 h) ?_
    · intro u hu
      have hm := Finset.mem_filter.mp hu
      have hw := Finset.mem_filter.mp hm.1
      have hu0 : u ⟨0, hn⟩ = -1 := (mem_cubePmInt_iff.mp hw.1 ⟨0, hn⟩).resolve_left hm.2
      have hfsum := hsum_flip hu0
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨hflip0_cube hw.1, by omega⟩, by simp [flip0, hu0]⟩, by omega⟩
    · intro v hv
      have hgt := Finset.mem_filter.mp hv
      have hp := Finset.mem_filter.mp hgt.1
      have hw := Finset.mem_filter.mp hp.1
      have hfu0 : flip0 v ⟨0, hn⟩ = -1 := by simp [flip0, hp.2]
      have hsum_v : ∑ k, v k = (∑ k, flip0 v k) + 2 := by
        simpa [hflip0_invol] using hsum_flip hfu0
      refine ⟨flip0 v, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨hflip0_cube hw.1, ?_⟩, ?_⟩, hflip0_invol v⟩
      · have hgt2 := hgt.2
        linarith
      · rw [hfu0]; decide
  have hWpEq_card : WpEq.card = Nat.choose (n - 1) ((n - 1) / 2) := by
    let I : Finset (Fin n) := Finset.univ.erase ⟨0, hn⟩
    have hI : I.card = n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
    rw [← hI, ← Finset.card_powersetCard]
    refine Finset.card_bij (fun u _ ↦ Finset.univ.filter fun k : Fin n ↦ u k = -1) ?_ ?_ ?_
    · intro u hu
      have heq := Finset.mem_filter.mp hu
      have hp := Finset.mem_filter.mp heq.1
      have hw := Finset.mem_filter.mp hp.1
      have hu1 := mem_cubePmInt_iff.mp hw.1
      have hsplit_u := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n))
        (fun k ↦ u k = -1) u).symm
      have h1 : ∀ k ∈ Finset.univ.filter (fun k ↦ ¬ u k = -1), u k = 1 :=
        fun k hk ↦ (hu1 k).resolve_right (Finset.mem_filter.mp hk).2
      rw [Finset.sum_congr rfl (fun k hk ↦ (Finset.mem_filter.mp hk).2),
        Finset.sum_congr rfl h1, Finset.sum_const, Finset.sum_const, nsmul_eq_mul,
        nsmul_eq_mul] at hsplit_u
      have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
        (p := fun k ↦ u k = -1)
      rw [Finset.card_fin] at htot
      have hsum_le : ∑ k, u k ≤ 2 := not_lt.mp heq.2
      have hsum_gt : 0 < ∑ k, u k := hw.2
      have hcard_lt : #{k : Fin n | u k = -1} = (n - 1) / 2 := by omega
      refine Finset.mem_powersetCard.mpr ⟨fun k hk ↦ Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩,
        hI ▸ hcard_lt⟩
      intro hk0
      have hk' : u ⟨0, hn⟩ = -1 := by simpa [hk0] using (Finset.mem_filter.mp hk).2
      rw [hp.2] at hk'; norm_num at hk'
    · intro u₁ hu₁ u₂ hu₂ hEq
      have h1 := mem_cubePmInt_iff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp
        (Finset.mem_filter.mp hu₁).1).1).1
      have h2 := mem_cubePmInt_iff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp
        (Finset.mem_filter.mp hu₂).1).1).1
      ext k
      have hm : (k ∈ Finset.univ.filter fun j ↦ u₁ j = -1) ↔
          (k ∈ Finset.univ.filter fun j ↦ u₂ j = -1) := by rw [hEq]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
      rcases h1 k with a | a <;> rcases h2 k with b | b <;> omega
    · intro S hS
      rw [Finset.mem_powersetCard] at hS
      have h0S : (⟨0, hn⟩ : Fin n) ∉ S := fun h0s ↦ (Finset.mem_erase.mp (hS.1 h0s)).1 rfl
      refine ⟨fun k ↦ if k ∈ S then -1 else 1, ?_, by ext k; simp⟩
      have hsum_ite : ∑ k : Fin n, (if k ∈ S then (-1 : ℤ) else 1) =
          (n : ℤ) - 2 * ((S.card : ℕ) : ℤ) := by
        rw [sum_ite_pm_one_int]; omega
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨mem_cubePmInt_iff.mpr fun k ↦ by split_ifs <;> simp, ?_⟩, ?_⟩, ?_⟩
      · rw [hsum_ite, hS.2, hI]; omega
      · simp [h0S]
      · rw [hsum_ite, hS.2, hI]; omega
  have hchoose_eq : Nat.choose (n - 1) ((n - 1) / 2) = Nat.choose (n - 1) (n / 2) := by
    by_cases he : Even n
    · obtain ⟨m, rfl⟩ := even_iff_exists_two_mul.mp he
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ m)
      rw [show 2 * (k + 1) - 1 = k + (k + 1) by omega,
        show (k + (k + 1)) / 2 = k by omega,
        show 2 * (k + 1) / 2 = k + 1 by omega]
      exact Nat.choose_symm_of_eq_add rfl
    · obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp he
      rw [hk, show (2 * k + 1 - 1) / 2 = k by omega, show (2 * k + 1) / 2 = k by omega]
  rw [Finset.sum_apply, hsplit, hWp_sum, hWm_sum, hWp_split, hWm_eq_WpGt, hWpEq_card, hchoose_eq]
  push_cast; ring

/-- For `1 ≤ n`, the sum of all vectors in `cubePmVectors n` with strictly positive coordinate sum
equals `Nat.choose (n - 1) (n / 2) • (fun _ ↦ 1)`. -/
theorem sum_pos_cubePmVectors {n : ℕ} (hn : 1 ≤ n) :
    ∑ u ∈ (cubePmVectors n).filter (fun u ↦ 0 < ∑ k, u k), u =
      (Nat.choose (n - 1) (n / 2) : ℝ) • (fun _ : Fin n ↦ 1) := by
  classical
  let castFun : (Fin n → ℤ) ↪ (Fin n → ℝ) :=
    ⟨fun v i ↦ (v i : ℝ), fun _ _ h ↦ funext fun i ↦ Int.cast_injective (congrFun h i)⟩
  have hfilt : (cubePmVectors n).filter (fun u ↦ 0 < ∑ k, u k) =
      ((cubePmInt n).filter (fun u ↦ 0 < ∑ k, u k)).map castFun := by
    ext u
    simp only [Finset.mem_filter, cubePmVectors_def, Finset.mem_map]
    constructor
    · rintro ⟨⟨v, hv, rfl⟩, hpos⟩
      refine ⟨v, ⟨hv, ?_⟩, rfl⟩
      change (0 : ℝ) < ∑ k : Fin n, (v k : ℝ) at hpos
      exact_mod_cast hpos
    · rintro ⟨v, ⟨hv, hpos⟩, rfl⟩
      refine ⟨⟨v, hv, rfl⟩, ?_⟩
      change (0 : ℝ) < ∑ k : Fin n, (v k : ℝ)
      exact_mod_cast hpos
  have hperm : ∀ i : Fin n,
      (∑ u ∈ (cubePmInt n).filter (fun u ↦ 0 < ∑ k, u k), u) i =
        (∑ u ∈ (cubePmInt n).filter (fun u ↦ 0 < ∑ k, u k), u) ⟨0, hn⟩ := by
    intro i
    let σ := Equiv.swap i ⟨0, hn⟩
    rw [Finset.sum_apply, Finset.sum_apply]
    refine Finset.sum_bij (fun u _ ↦ u ∘ σ) ?_
      (fun u₁ _ u₂ _ h ↦ funext fun k ↦ by simpa using congrFun h (σ.symm k)) ?_
      (fun u _ ↦ by simp [σ])
    · intro u hu
      rw [Finset.mem_filter, mem_cubePmInt_iff] at hu ⊢
      refine ⟨fun k ↦ hu.1 (σ k), ?_⟩
      change 0 < ∑ k, u (σ k); rw [Equiv.sum_comp σ u]; exact hu.2
    · intro u hu
      rw [Finset.mem_filter, mem_cubePmInt_iff] at hu
      refine ⟨u ∘ σ.symm, Finset.mem_filter.mpr ⟨mem_cubePmInt_iff.mpr fun k ↦ hu.1 (σ.symm k),
        ?_⟩, by ext k; simp⟩
      change 0 < ∑ k, u (σ.symm k); rw [Equiv.sum_comp σ.symm u]; exact hu.2
  rw [hfilt, Finset.sum_map]
  ext i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_one, castFun]
  have hi := hperm i
  rw [Finset.sum_apply] at hi
  rw [sum_pos_cubePmInt_coord_zero hn] at hi
  change (∑ x ∈ (cubePmInt n).filter (fun u ↦ 0 < ∑ k, u k), (x i : ℝ)) =
    ((Nat.choose (n - 1) (n / 2) : ℤ) : ℝ)
  exact_mod_cast hi

/-- For `1 ≤ n`, signing each `v ∈ specialGameVectors n` by `+1` if `0 < ∑ k, v k`, `-1` if
`∑ k, v k < 0`, and `0` if `∑ k, v k = 0` yields `Nat.choose (n - 1) (n / 2) • (fun _ ↦ 1)`. -/
theorem sum_sign_specialGameVectors_sdiff_middleLayer {n : ℕ} (hn : 1 ≤ n) :
    ∑ v ∈ specialGameVectors n,
        (if 0 < ∑ k, v k then (1 : ℝ) else if ∑ k, v k < 0 then -1 else 0) • v =
      (Nat.choose (n - 1) (n / 2) : ℝ) • (fun _ : Fin n ↦ 1) := by
  classical
  let Vp := (specialGameVectors n).filter (fun v ↦ 0 < ∑ k, v k)
  let Vm := (specialGameVectors n).filter (fun v ↦ ∑ k, v k < 0)
  let Wp := (cubePmVectors n).filter (fun u ↦ 0 < ∑ k, u k)
  have hWp_split : Wp = Vp ∪ Vm.image Neg.neg := by
    ext u
    simp only [Wp, Vp, Vm, Finset.mem_union, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨hu_cube, hpos⟩
      rw [cubePmVectors_eq_union hn, Finset.mem_union, Finset.mem_image] at hu_cube
      rcases hu_cube with huV | ⟨v, hvV, rfl⟩
      · exact Or.inl ⟨huV, hpos⟩
      · refine Or.inr ⟨v, ⟨hvV, ?_⟩, rfl⟩
        simp only [Pi.neg_apply, Finset.sum_neg_distrib, neg_pos] at hpos; exact hpos
    · rintro (⟨huV, hpos⟩ | ⟨v, ⟨hvV, hneg⟩, rfl⟩)
      · exact ⟨specialGameVectors_subset_cubePmVectors n huV, hpos⟩
      · refine ⟨?_, by simp [hneg]⟩
        rw [cubePmVectors_eq_union hn]
        exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hvV)
  have hWp_disj : Disjoint Vp (Vm.image Neg.neg) :=
    Finset.disjoint_of_subset_left (Finset.filter_subset _ _)
      (Finset.disjoint_of_subset_right (Finset.image_subset_image (Finset.filter_subset _ _))
        (disjoint_specialGameVectors_neg hn))
  have hsum_Vm : ∑ u ∈ Vm.image Neg.neg, u = -∑ v ∈ Vm, v := by
    rw [Finset.sum_image (fun a _ b _ h ↦ neg_inj.mp h), Finset.sum_neg_distrib]
  have hWp_sum : ∑ u ∈ Wp, u = (∑ v ∈ Vp, v) - ∑ v ∈ Vm, v := by
    rw [hWp_split, Finset.sum_union hWp_disj, hsum_Vm, sub_eq_add_neg]
  have hLHS : ∑ v ∈ specialGameVectors n,
      (if 0 < ∑ k, v k then (1 : ℝ) else if ∑ k, v k < 0 then -1 else 0) • v =
      (∑ v ∈ Vp, v) - ∑ v ∈ Vm, v := by
    rw [← Finset.sum_filter_add_sum_filter_not (specialGameVectors n) (fun v ↦ 0 < ∑ k, v k)]
    have h1 : ∑ v ∈ Vp, (if 0 < ∑ k, v k then (1 : ℝ) else if ∑ k, v k < 0 then -1 else 0) • v =
        ∑ v ∈ Vp, v := Finset.sum_congr rfl fun v hv ↦ by
      simp [(Finset.mem_filter.mp hv).2]
    let Vnm := (specialGameVectors n).filter (fun v ↦ ¬ 0 < ∑ k, v k)
    have h2 : ∑ v ∈ Vnm, (if 0 < ∑ k, v k then (1 : ℝ) else if ∑ k, v k < 0 then -1 else 0) • v =
        -∑ v ∈ Vm, v := by
      rw [← Finset.sum_filter_add_sum_filter_not Vnm (fun v ↦ ∑ k, v k < 0)]
      have hf1 : Vnm.filter (fun v ↦ ∑ k, v k < 0) = Vm := by
        ext v; simp only [Vnm, Vm, Finset.mem_filter]
        exact ⟨fun ⟨⟨hv, _⟩, hneg⟩ ↦ ⟨hv, hneg⟩, fun ⟨hv, hneg⟩ ↦ ⟨⟨hv, not_lt.mpr hneg.le⟩, hneg⟩⟩
      have hzero : ∑ v ∈ Vnm.filter (fun v ↦ ¬ ∑ k, v k < 0),
          (if 0 < ∑ k, v k then (1 : ℝ) else if ∑ k, v k < 0 then -1 else 0) • v = 0 :=
        Finset.sum_eq_zero fun v hv ↦ by
          have hm := Finset.mem_filter.mp hv
          have hnm := Finset.mem_filter.mp hm.1
          simp [hnm.2, hm.2]
      rw [hf1, hzero, add_zero, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun v hv ↦ by
        have hv_lt := (Finset.mem_filter.mp hv).2
        simp [not_lt.mpr hv_lt.le, hv_lt]
    change (∑ v ∈ Vp, _) + (∑ v ∈ Vnm, _) = _
    rw [h1, h2, sub_eq_add_neg]
  rw [hLHS, ← hWp_sum]
  exact sum_pos_cubePmVectors hn

/-- For `1 ≤ n`, `r = ∑_{v ∈ V, ∑ v > 0} (∑ v)` equals
`(n / 2) * Nat.choose (n - 1) (n / 2) + 2 ^ (n - 2)` (expressed in doubled form `2 * r`). -/
theorem two_mul_sum_pos_specialGameVectors {n : ℕ} (hn : 1 ≤ n) :
    2 * ∑ v ∈ (specialGameVectors n).filter (fun v ↦ 0 < ∑ k, v k), (∑ k, v k) =
      (n : ℝ) * (Nat.choose (n - 1) (n / 2) : ℝ) + (2 : ℝ) ^ (n - 1) := by
  let Vp := (specialGameVectors n).filter (fun v ↦ 0 < ∑ k, v k)
  let Vm := (specialGameVectors n).filter (fun v ↦ ∑ k, v k < 0)
  have hsum_all : ∑ v ∈ specialGameVectors n, (∑ k, v k) = (2 : ℝ) ^ (n - 1) := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_apply]
    have hs := sum_specialGameVectors_eq_single hn
    rw [hs]
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    rw [Finset.sum_eq_single ⟨0, hn⟩ (fun k _ hk ↦ Pi.single_eq_of_ne hk 1)
      (fun h ↦ absurd (Finset.mem_univ _) h), Pi.single_eq_same, mul_one]
  have hsplit_all : ∑ v ∈ specialGameVectors n, (∑ k, v k) =
      (∑ v ∈ Vp, ∑ k, v k) + ∑ v ∈ Vm, ∑ k, v k := by
    rw [← Finset.sum_filter_add_sum_filter_not (specialGameVectors n) (fun v ↦ 0 < ∑ k, v k)]
    congr 1
    let Vnm := (specialGameVectors n).filter (fun v ↦ ¬ 0 < ∑ k, v k)
    change ∑ v ∈ Vnm, (∑ k, v k) = _
    rw [← Finset.sum_filter_add_sum_filter_not Vnm (fun v ↦ ∑ k, v k < 0)]
    have hf1 : Vnm.filter (fun v ↦ ∑ k, v k < 0) = Vm := by
      ext v; simp only [Vnm, Vm, Finset.mem_filter]
      exact ⟨fun ⟨⟨hv, _⟩, hneg⟩ ↦ ⟨hv, hneg⟩, fun ⟨hv, hneg⟩ ↦ ⟨⟨hv, not_lt.mpr hneg.le⟩, hneg⟩⟩
    have hzero : ∑ v ∈ Vnm.filter (fun v ↦ ¬ ∑ k, v k < 0), ∑ k, v k = 0 :=
      Finset.sum_eq_zero fun v hv ↦ by
        have hm := Finset.mem_filter.mp hv
        have hnm := Finset.mem_filter.mp hm.1
        linarith [not_lt.mp hnm.2, not_lt.mp hm.2]
    rw [hf1, hzero, add_zero]
  have hdiff_all : (∑ v ∈ Vp, ∑ k, v k) - ∑ v ∈ Vm, ∑ k, v k =
      (n : ℝ) * (Nat.choose (n - 1) (n / 2) : ℝ) := by
    have hs := sum_sign_specialGameVectors_sdiff_middleLayer hn
    have hs' : ∑ k : Fin n, (∑ v ∈ specialGameVectors n,
        (if 0 < ∑ j, v j then (1 : ℝ) else if ∑ j, v j < 0 then -1 else 0) • v) k =
        ∑ k : Fin n, ((Nat.choose (n - 1) (n / 2) : ℝ) • (fun _ : Fin n ↦ 1)) k := by
      rw [hs]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_one, Finset.sum_const,
      Finset.card_fin, nsmul_eq_mul] at hs'
    rw [Finset.sum_comm] at hs'
    have hleft : ∑ v ∈ specialGameVectors n,
        ∑ k : Fin n, (if 0 < ∑ j, v j then (1 : ℝ) else if ∑ j, v j < 0 then -1 else 0) * v k =
        (∑ v ∈ Vp, ∑ k, v k) - ∑ v ∈ Vm, ∑ k, v k := by
      simp_rw [← Finset.mul_sum]
      rw [← Finset.sum_filter_add_sum_filter_not (specialGameVectors n) (fun v ↦ 0 < ∑ k, v k)]
      have h1 : ∑ v ∈ Vp,
          (if 0 < ∑ j, v j then (1 : ℝ) else if ∑ j, v j < 0 then -1 else 0) * ∑ k, v k =
          ∑ v ∈ Vp, ∑ k, v k := Finset.sum_congr rfl fun v hv ↦ by
        simp [(Finset.mem_filter.mp hv).2]
      let Vnm := (specialGameVectors n).filter (fun v ↦ ¬ 0 < ∑ k, v k)
      have h2 : ∑ v ∈ Vnm,
          (if 0 < ∑ j, v j then (1 : ℝ) else if ∑ j, v j < 0 then -1 else 0) * ∑ k, v k =
          -∑ v ∈ Vm, ∑ k, v k := by
        rw [← Finset.sum_filter_add_sum_filter_not Vnm (fun v ↦ ∑ k, v k < 0)]
        have hf1 : Vnm.filter (fun v ↦ ∑ k, v k < 0) = Vm := by
          ext v; simp only [Vnm, Vm, Finset.mem_filter]
          exact ⟨fun ⟨⟨hv, _⟩, hneg⟩ ↦ ⟨hv, hneg⟩,
            fun ⟨hv, hneg⟩ ↦ ⟨⟨hv, not_lt.mpr hneg.le⟩, hneg⟩⟩
        have hzero : ∑ v ∈ Vnm.filter (fun v ↦ ¬ ∑ k, v k < 0),
            (if 0 < ∑ j, v j then (1 : ℝ) else if ∑ j, v j < 0 then -1 else 0) * ∑ k, v k = 0 :=
          Finset.sum_eq_zero fun v hv ↦ by
            have hm := Finset.mem_filter.mp hv
            have hnm := Finset.mem_filter.mp hm.1
            simp [hnm.2, hm.2]
        rw [hf1, hzero, add_zero, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun v hv ↦ by
          have hv_lt := (Finset.mem_filter.mp hv).2
          simp [not_lt.mpr hv_lt.le, hv_lt]
      change (∑ v ∈ Vp, _) + (∑ v ∈ Vnm, _) = _
      rw [h1, h2, sub_eq_add_neg]
    linarith
  linarith

end PositiveHypercubeSum

end Papers.arxiv_2512_03273
