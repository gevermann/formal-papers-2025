module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niccolo' Castronuovo, Alberto Dennunzio,
   Luciano Margara, "Decidability and Characterization of Expansivity for Group Cellular
   Automata", arXiv:2510.14568, https://arxiv.org/abs/2510.14568. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_14568.GardenOfEden

import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Int.Interval
import Mathlib.Order.WithBot
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Compactness.Compact

/-!
# Left/Right Fronts, Uniform Lyapunov Bound, and Angular Configurations

Formalizes the Section 4 front machinery of *Decidability and Characterization of Expansivity
for Group Cellular Automata* (`arXiv:2510.14568`, `main.tex`
§4, lines 525–836):

## Main definitions

- `LeftFront`, `RightFront`: the sets `L(k)` and `R(k)` of left and right fronts
  (`main.tex:527-528`).
- `leftPos`, `rightPos`: front positions in `WithBot ℤ` and `WithTop ℤ`.
- `reflectConfig`, `GCA.reflect`: spatial reflection `c_i ↦ c_{-i}` swapping left and right fronts.
- `IsLowerAngular`, `IsUpperAngular` (Definition 3, `angular`, `main.tex:635-643`).

## Main results

- `GCA.isExpansive_iff_front` and `GCA.isPositivelyExpansive_iff_front` (**Remark 1**,
  `exp_vs_front`, `main.tex:555-568`).
- `GCA.isExpansive_iff_exists_uniform_front_bound` (**Lemma 1**, `lyapunov`, `main.tex:587-630`).
- `GCA.upperAngular_step` and `GCA.lowerAngular_step` (**Lemma 2**, `l1`, `main.tex:782-804`).
- `GCA.not_isLowerAngular_of_pos_gt` (**Lemma 3**, `noangular`, `main.tex:814-836`).
-/

public section

namespace Papers.arxiv_2510_14568

open Set

/-! ### Left fronts, right fronts, positions, and spatial reflection -/

/-- Left fronts at position `k`: `L(k) = { c ∈ G^ℤ : c_k ≠ 1 ∧ ∀ i > k, c_i = 1 }`
(`main.tex:527`). -/
def LeftFront (G : Type*) [Group G] (k : ℤ) : Set (ℤ → G) :=
  { c : ℤ → G | c k ≠ 1 ∧ ∀ i : ℤ, k < i → c i = 1 }

/-- Right fronts at position `k`: `R(k) = { c ∈ G^ℤ : c_k ≠ 1 ∧ ∀ i < k, c_i = 1 }`
(`main.tex:528`). -/
def RightFront (G : Type*) [Group G] (k : ℤ) : Set (ℤ → G) :=
  { c : ℤ → G | c k ≠ 1 ∧ ∀ i : ℤ, i < k → c i = 1 }

variable {G : Type*} [Group G]

theorem mem_leftFront_iff {k : ℤ} {c : ℤ → G} :
    c ∈ LeftFront G k ↔ c k ≠ 1 ∧ ∀ i : ℤ, k < i → c i = 1 := by rfl

theorem mem_rightFront_iff {k : ℤ} {c : ℤ → G} :
    c ∈ RightFront G k ↔ c k ≠ 1 ∧ ∀ i : ℤ, i < k → c i = 1 := by rfl

/-- Configuration `c` is eventually `1` to the right: `∃ M, ∀ i > M, c i = 1`. -/
def IsRightZero (c : ℤ → G) : Prop :=
  ∃ M : ℤ, ∀ i : ℤ, M < i → c i = 1

theorem isRightZero_iff {c : ℤ → G} :
    IsRightZero c ↔ ∃ M : ℤ, ∀ i : ℤ, M < i → c i = 1 := by rfl

/-- Configuration `c` is eventually `1` to the left: `∃ M, ∀ i < M, c i = 1`. -/
def IsLeftZero (c : ℤ → G) : Prop :=
  ∃ M : ℤ, ∀ i : ℤ, i < M → c i = 1

theorem isLeftZero_iff {c : ℤ → G} :
    IsLeftZero c ↔ ∃ M : ℤ, ∀ i : ℤ, i < M → c i = 1 := by rfl

/-- Position of a right-zero configuration in `WithBot ℤ` (`⊥` if `c = 1` or not a left front,
and `(k : WithBot ℤ)` when `c ∈ LeftFront G k`, `main.tex:533`). -/
noncomputable def leftPos (c : ℤ → G) : WithBot ℤ := by
  classical
  exact if h : ∃ k : ℤ, c ∈ LeftFront G k then WithBot.some (Classical.choose h) else ⊥

/-- Position of a left-zero configuration in `WithTop ℤ` (`⊤` if `c = 1` or not a right front,
and `(k : WithTop ℤ)` when `c ∈ RightFront G k`, `main.tex:533`). -/
noncomputable def rightPos (c : ℤ → G) : WithTop ℤ := by
  classical
  exact if h : ∃ k : ℤ, c ∈ RightFront G k then WithTop.some (Classical.choose h) else ⊤

theorem leftFront_unique {c : ℤ → G} {k₁ k₂ : ℤ}
    (h₁ : c ∈ LeftFront G k₁) (h₂ : c ∈ LeftFront G k₂) : k₁ = k₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact h₂.1 (h₁.2 k₂ hlt)
  · exact h₁.1 (h₂.2 k₁ hgt)

theorem rightFront_unique {c : ℤ → G} {k₁ k₂ : ℤ}
    (h₁ : c ∈ RightFront G k₁) (h₂ : c ∈ RightFront G k₂) : k₁ = k₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact h₁.1 (h₂.2 k₁ hlt)
  · exact h₂.1 (h₁.2 k₂ hgt)

theorem leftPos_eq_coe_of_mem {c : ℤ → G} {k : ℤ} (h : c ∈ LeftFront G k) :
    leftPos c = (k : WithBot ℤ) := by
  classical
  have hex : ∃ k' : ℤ, c ∈ LeftFront G k' := ⟨k, h⟩
  unfold leftPos
  simp only [hex, ↓reduceDIte]
  exact congrArg WithBot.some (leftFront_unique (Classical.choose_spec hex) h)

theorem rightPos_eq_coe_of_mem {c : ℤ → G} {k : ℤ} (h : c ∈ RightFront G k) :
    rightPos c = (k : WithTop ℤ) := by
  classical
  have hex : ∃ k' : ℤ, c ∈ RightFront G k' := ⟨k, h⟩
  unfold rightPos
  simp only [hex, ↓reduceDIte]
  exact congrArg WithTop.some (rightFront_unique (Classical.choose_spec hex) h)

/-- Every non-identity right-zero configuration belongs to `LeftFront G k` for a unique `k`. -/
theorem exists_mem_leftFront_of_isRightZero {c : ℤ → G} (hrc : IsRightZero c) (hne : c ≠ 1) :
    ∃ k : ℤ, c ∈ LeftFront G k := by
  classical
  obtain ⟨M, hM⟩ := hrc
  have hex : ∃ j : ℤ, c j ≠ 1 := by
    by_contra h
    push Not at h
    exact hne (funext h)
  obtain ⟨j₀, hj₀⟩ := hex
  have hj₀_le : j₀ ≤ M := by
    by_contra hgt
    exact hj₀ (hM j₀ (not_le.mp hgt))
  -- Find the minimum `d : ℕ` with `c (M - d) ≠ 1`.
  have hex_nat : ∃ d : ℕ, c (M - (d : ℤ)) ≠ 1 := by
    refine ⟨(M - j₀).toNat, ?_⟩
    have heq : M - ((M - j₀).toNat : ℤ) = j₀ := by omega
    rwa [heq]
  let d := Nat.find hex_nat
  refine ⟨M - (d : ℤ), Nat.find_spec hex_nat, fun i hi ↦ ?_⟩
  by_cases hiM : M < i
  · exact hM i hiM
  · have hi_le : i ≤ M := not_lt.mp hiM
    have hd' : (M - i).toNat < d := by omega
    have hspec := Nat.find_min hex_nat hd'
    have heq : M - ((M - i).toNat : ℤ) = i := by omega
    rw [heq] at hspec
    exact not_not.mp hspec

/-- Every non-identity left-zero configuration belongs to `RightFront G k` for a unique `k`. -/
theorem exists_mem_rightFront_of_isLeftZero {c : ℤ → G} (hlc : IsLeftZero c) (hne : c ≠ 1) :
    ∃ k : ℤ, c ∈ RightFront G k := by
  classical
  obtain ⟨M, hM⟩ := hlc
  have hex : ∃ j : ℤ, c j ≠ 1 := by
    by_contra h; push Not at h; exact hne (funext h)
  obtain ⟨j₀, hj₀⟩ := hex
  have hM_le : M ≤ j₀ := by
    by_contra hlt
    exact hj₀ (hM j₀ (not_le.mp hlt))
  have hex_nat : ∃ d : ℕ, c (M + (d : ℤ)) ≠ 1 := by
    refine ⟨(j₀ - M).toNat, ?_⟩
    have heq : M + ((j₀ - M).toNat : ℤ) = j₀ := by omega
    rwa [heq]
  let d := Nat.find hex_nat
  refine ⟨M + (d : ℤ), Nat.find_spec hex_nat, fun i hi ↦ ?_⟩
  by_cases hiM : i < M
  · exact hM i hiM
  · have hM_le_i : M ≤ i := not_lt.mp hiM
    have hd' : (i - M).toNat < d := by omega
    have hspec := Nat.find_min hex_nat hd'
    have heq : M + ((i - M).toNat : ℤ) = i := by omega
    rw [heq] at hspec
    exact not_not.mp hspec

theorem leftPos_gt_iff_of_isRightZero {c : ℤ → G} (hrc : IsRightZero c) (k : ℤ) :
    (k : WithBot ℤ) < leftPos c ↔ ∃ j : ℤ, k < j ∧ c j ≠ 1 := by
  by_cases hc : c = 1
  · subst hc
    have hbot : leftPos (1 : ℤ → G) = ⊥ := by
      classical
      unfold leftPos
      have hno : ¬ ∃ k' : ℤ, (1 : ℤ → G) ∈ LeftFront G k' := by
        rintro ⟨k', hk', _⟩; exact hk' rfl
      simp [hno]
    simp [hbot]
  · obtain ⟨k', hk'⟩ := exists_mem_leftFront_of_isRightZero hrc hc
    rw [leftPos_eq_coe_of_mem hk', WithBot.coe_lt_coe]
    constructor
    · intro hlt; exact ⟨k', hlt, hk'.1⟩
    · rintro ⟨j, hkj, hjne⟩
      by_contra hle
      exact hjne (hk'.2 j (lt_of_le_of_lt (not_lt.mp hle) hkj))

theorem leftPos_le_iff_of_isRightZero {c : ℤ → G} (hrc : IsRightZero c) (k : ℤ) :
    leftPos c ≤ (k : WithBot ℤ) ↔ ∀ j : ℤ, k < j → c j = 1 := by
  rw [← not_lt, leftPos_gt_iff_of_isRightZero hrc]
  push Not
  rfl

theorem rightPos_lt_iff_of_isLeftZero {c : ℤ → G} (hlc : IsLeftZero c) (k : ℤ) :
    rightPos c < (k : WithTop ℤ) ↔ ∃ j : ℤ, j < k ∧ c j ≠ 1 := by
  by_cases hc : c = 1
  · subst hc
    have htop : rightPos (1 : ℤ → G) = ⊤ := by
      classical
      unfold rightPos
      have hno : ¬ ∃ k' : ℤ, (1 : ℤ → G) ∈ RightFront G k' := by
        rintro ⟨k', hk', _⟩; exact hk' rfl
      simp [hno]
    simp [htop]
  · obtain ⟨k', hk'⟩ := exists_mem_rightFront_of_isLeftZero hlc hc
    rw [rightPos_eq_coe_of_mem hk', WithTop.coe_lt_coe]
    constructor
    · intro hlt; exact ⟨k', hlt, hk'.1⟩
    · rintro ⟨j, hjk, hjne⟩
      by_contra hge
      exact hjne (hk'.2 j (lt_of_lt_of_le hjk (not_lt.mp hge)))

theorem rightPos_ge_iff_of_isLeftZero {c : ℤ → G} (hlc : IsLeftZero c) (k : ℤ) :
    (k : WithTop ℤ) ≤ rightPos c ↔ ∀ j : ℤ, j < k → c j = 1 := by
  rw [← not_lt, rightPos_lt_iff_of_isLeftZero hlc]
  push Not
  rfl

/-- Applying any GCA `F` on a group `G` preserves `IsRightZero`, shifting the right bound by at
most the radius `ρ`. -/
theorem GCA.isRightZero_map (F : GCA G) {c : ℤ → G} (hrc : IsRightZero c) :
    IsRightZero (F c) := by
  obtain ⟨ρ, L, rfl⟩ := F.exists_localGCA
  obtain ⟨M, hM⟩ := hrc
  refine ⟨M + (ρ : ℤ), fun i hi ↦ ?_⟩
  have heq : L.toGCA c i = L.toGCA 1 i := by
    apply localGCA_eq_of_agree L
    intro j hj
    rw [abs_le] at hj
    exact hM j (by omega)
  rw [heq, map_one]; rfl

theorem GCA.isLeftZero_map (F : GCA G) {c : ℤ → G} (hlc : IsLeftZero c) :
    IsLeftZero (F c) := by
  obtain ⟨ρ, L, rfl⟩ := F.exists_localGCA
  obtain ⟨M, hM⟩ := hlc
  refine ⟨M - (ρ : ℤ), fun i hi ↦ ?_⟩
  have heq : L.toGCA c i = L.toGCA 1 i := by
    apply localGCA_eq_of_agree L
    intro j hj
    rw [abs_le] at hj
    exact hM j (by omega)
  rw [heq, map_one]; rfl

theorem GCA.isRightZero_iterate (F : GCA G) (n : ℕ) {c : ℤ → G} (hrc : IsRightZero c) :
    IsRightZero (F^[n] c) := by
  rw [← F.pow_apply]
  exact (F.pow n).isRightZero_map hrc

theorem GCA.isLeftZero_iterate (F : GCA G) (n : ℕ) {c : ℤ → G} (hlc : IsLeftZero c) :
    IsLeftZero (F^[n] c) := by
  rw [← F.pow_apply]
  exact (F.pow n).isLeftZero_map hlc

/-- Radius bound on left front movement: if `F` has radius `ρ` and `c ∈ LeftFront G k`, then
`leftPos (F c) ≤ k + ρ`. -/
theorem LocalGCA.leftPos_le_add_radius {ρ : ℕ} (L : LocalGCA G ρ) {c : ℤ → G} {k : ℤ}
    (hc : ∀ i : ℤ, k < i → c i = 1) :
    ∀ i : ℤ, k + (ρ : ℤ) < i → L.toGCA c i = 1 := by
  intro i hi
  have heq : L.toGCA c i = L.toGCA 1 i := by
    apply GCA.localGCA_eq_of_agree L
    intro j hj
    rw [abs_le] at hj
    exact hc j (by omega)
  rw [heq, map_one]; rfl

theorem LocalGCA.leftPos_iterate_le_add {ρ : ℕ} (L : LocalGCA G ρ) (m : ℕ) {c : ℤ → G} {k : ℤ}
    (hc : ∀ i : ℤ, k < i → c i = 1) :
    ∀ i : ℤ, k + (m : ℤ) * (ρ : ℤ) < i → L.toGCA^[m] c i = 1 := by
  induction m generalizing c k with
  | zero =>
    intro i hi
    simpa using hc i (by simpa using hi)
  | succ m ih =>
    intro i hi
    rw [Function.iterate_succ_apply']
    apply L.leftPos_le_add_radius (k := k + (m : ℤ) * (ρ : ℤ))
    · exact ih hc
    · push_cast at hi; linarith

/-- Spatial reflection `rev(c)_i = c_{-i}` on `ℤ → G`. -/
@[expose]
def reflectConfig (c : ℤ → G) : ℤ → G := fun i ↦ c (-i)

omit [Group G] in
@[simp]
theorem reflectConfig_apply (c : ℤ → G) (i : ℤ) : reflectConfig c i = c (-i) := rfl

omit [Group G] in
@[simp]
theorem reflectConfig_involutive (c : ℤ → G) : reflectConfig (reflectConfig c) = c := by
  ext i; simp

@[simp]
theorem reflectConfig_one : reflectConfig (1 : ℤ → G) = 1 := rfl

theorem reflectConfig_mem_leftFront_iff {c : ℤ → G} {k : ℤ} :
    reflectConfig c ∈ LeftFront G (-k) ↔ c ∈ RightFront G k := by
  simp only [mem_leftFront_iff, mem_rightFront_iff, reflectConfig_apply, neg_neg]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun i hi ↦ ?_⟩
    simpa using h2 (-i) (by omega)
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun i hi ↦ h2 (-i) (by omega)⟩

/-- Spatial reflection of a GCA: `(F.reflect) c = rev (F (rev c))`. -/
def GCA.reflect (F : GCA G) : GCA G where
  toMonoidHom :=
    { toFun := fun c ↦ reflectConfig (F (reflectConfig c))
      map_one' := by
        ext i
        have h1 : reflectConfig (1 : ℤ → G) = 1 := rfl
        change F (reflectConfig 1) (-i) = 1
        rw [h1, map_one]; rfl
      map_mul' := fun c₁ c₂ ↦ by
        ext i
        have hm : reflectConfig (c₁ * c₂) = reflectConfig c₁ * reflectConfig c₂ := rfl
        change F (reflectConfig (c₁ * c₂)) (-i) =
          F (reflectConfig c₁) (-i) * F (reflectConfig c₂) (-i)
        rw [hm, map_mul]; rfl }
  continuous_toFun := by
    let : TopologicalSpace G := ⊥
    have : DiscreteTopology G := ⟨rfl⟩
    have hrev : Continuous (reflectConfig (G := G)) :=
      continuous_pi fun i ↦ continuous_apply (-i)
    exact hrev.comp (F.continuous_toFun.comp hrev)
  comm_shift c := by
    ext i
    have hsh : reflectConfig (shiftMap c) = shiftZ (-1) (reflectConfig c) := by
      ext j; simp [shiftMap_apply, shiftZ_apply]; congr 1; omega
    simp only [MonoidHom.coe_mk, OneHom.coe_mk, shiftMap_apply, reflectConfig_apply]
    rw [hsh, F.map_shiftZ, shiftZ_apply]
    exact congrArg (F (reflectConfig c)) (by omega)

@[simp]
theorem GCA.reflect_apply (F : GCA G) (c : ℤ → G) (i : ℤ) :
    F.reflect c i = F (reflectConfig c) (-i) := by rfl

theorem GCA.reflect_iterate (F : GCA G) (n : ℕ) (c : ℤ → G) :
    F.reflect^[n] c = reflectConfig (F^[n] (reflectConfig c)) := by
  induction n generalizing c with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    ext i
    rw [GCA.reflect_apply, reflectConfig_involutive, reflectConfig_apply]

theorem GCA.reflect_injective_iff (F : GCA G) :
    Function.Injective F.reflect ↔ Function.Injective F := by
  constructor
  · intro h c₁ c₂ heq
    have h1 : F.reflect (reflectConfig c₁) = F.reflect (reflectConfig c₂) := by
      ext i; simp [GCA.reflect_apply, heq]
    have h2 := h h1
    simpa using congrArg reflectConfig h2
  · intro h c₁ c₂ heq
    have h1 : F (reflectConfig c₁) = F (reflectConfig c₂) := by
      ext i
      have := congrFun heq (-i)
      simpa [GCA.reflect_apply] using this
    have h2 := h h1
    simpa using congrArg reflectConfig h2

theorem GCA.reflect_zpow [Finite G] (F : GCA G) (hinj : Function.Injective F) (n : ℤ)
    (c : ℤ → G) :
    F.reflect.zpow (F.reflect_injective_iff.mpr hinj) n c =
      reflectConfig (F.zpow hinj n (reflectConfig c)) := by
  have hrinj := F.reflect_injective_iff.mpr hinj
  have hinv : F.reflect.invOfInjective hrinj = (F.invOfInjective hinj).reflect := by
    ext x i
    apply (F.reflect_injective_iff.mpr hinj) |> fun h ↦ by
      have h1 : F.reflect (F.reflect.invOfInjective hrinj x) =
          F.reflect ((F.invOfInjective hinj).reflect x) := by
        rw [apply_invOfInjective]
        ext j
        rw [GCA.reflect_apply]
        have h2 : reflectConfig ((F.invOfInjective hinj).reflect x) =
            F.invOfInjective hinj (reflectConfig x) := by
          ext k; simp [GCA.reflect_apply]
        rw [h2, apply_invOfInjective, reflectConfig_apply, neg_neg]
      exact congrFun (h h1) i
  cases n with
  | ofNat n =>
    change F.reflect.zpow hrinj (n : ℤ) c = reflectConfig (F.zpow hinj (n : ℤ) (reflectConfig c))
    rw [zpow_natCast, zpow_natCast, pow_apply, pow_apply]
    exact F.reflect_iterate n c
  | negSucc n =>
    rw [zpow_negSucc, zpow_negSucc, pow_apply, pow_apply, hinv]
    exact (F.invOfInjective hinj).reflect_iterate (n + 1) c

theorem GCA.isExpansive_reflect_iff [Finite G] (F : GCA G) (hinj : Function.Injective F) :
    F.reflect.IsExpansive ↔ F.IsExpansive := by
  have hrinj := F.reflect_injective_iff.mpr hinj
  rw [F.reflect.isExpansive_iff_exists_window_zpow hrinj, F.isExpansive_iff_exists_window_zpow hinj]
  constructor
  · rintro ⟨M, hM⟩
    refine ⟨M, fun c hc ↦ ?_⟩
    have h1 : reflectConfig c = 1 := hM (reflectConfig c) fun n j hj ↦ by
      rw [F.reflect_zpow hinj, reflectConfig_apply, reflectConfig_involutive]
      exact hc n (-j) (by rwa [abs_neg])
    simpa using congrArg reflectConfig h1
  · rintro ⟨M, hM⟩
    refine ⟨M, fun c hc ↦ ?_⟩
    have h1 : reflectConfig c = 1 := hM (reflectConfig c) fun n j hj ↦ by
      have := hc n (-j) (by rwa [abs_neg])
      rw [F.reflect_zpow hinj, reflectConfig_apply, neg_neg] at this
      exact this
    simpa using congrArg reflectConfig h1

theorem GCA.isPositivelyExpansive_reflect_iff (F : GCA G) :
    F.reflect.IsPositivelyExpansive ↔ F.IsPositivelyExpansive := by
  rw [F.reflect.isPositivelyExpansive_iff_exists_window, F.isPositivelyExpansive_iff_exists_window]
  constructor
  · rintro ⟨M, hM⟩
    refine ⟨M, fun c hc ↦ ?_⟩
    have h1 : reflectConfig c = 1 := hM (reflectConfig c) fun n j hj ↦ by
      rw [F.reflect_iterate, reflectConfig_apply, reflectConfig_involutive]
      exact hc n (-j) (by rwa [abs_neg])
    simpa using congrArg reflectConfig h1
  · rintro ⟨M, hM⟩
    refine ⟨M, fun c hc ↦ ?_⟩
    have h1 : reflectConfig c = 1 := hM (reflectConfig c) fun n j hj ↦ by
      have := hc n (-j) (by rwa [abs_neg])
      rw [F.reflect_iterate, reflectConfig_apply, neg_neg] at this
      exact this
    simpa using congrArg reflectConfig h1

/-! ### Shift-invariance of front conditions and Remark 1 (`exp_vs_front`) -/

private theorem shiftZ_mem_leftFront_iff {z k : ℤ} {c : ℤ → G} :
    shiftZ z c ∈ LeftFront G k ↔ c ∈ LeftFront G (k + z) := by
  simp only [mem_leftFront_iff, shiftZ_apply]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun i hi ↦ ?_⟩
    have := h2 (i - z) (by omega)
    simpa using this
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun i hi ↦ h2 (i + z) (by omega)⟩

private theorem shiftZ_mem_rightFront_iff {z k : ℤ} {c : ℤ → G} :
    shiftZ z c ∈ RightFront G k ↔ c ∈ RightFront G (k + z) := by
  simp only [mem_rightFront_iff, shiftZ_apply]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun i hi ↦ ?_⟩
    have := h2 (i - z) (by omega)
    simpa using this
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun i hi ↦ h2 (i + z) (by omega)⟩

/-- Half-line splitting lemma: if `F` has radius `ρ` and `F^[n] c` vanishes on `[-ρ, ρ]` for all
`n`, then the left-half truncation `c⁻` evolves identically to `c` on `(-∞, 0]` and vanishes
identically on `(0, +∞)`. -/
private theorem leftHalf_iterate_eq {ρ : ℕ} (L : LocalGCA G ρ) {c : ℤ → G}
    (hzero : ∀ n : ℕ, ∀ j : ℤ, |j| ≤ ρ → L.toGCA^[n] c j = 1) :
    let cL : ℤ → G := fun j ↦ if j ≤ 0 then c j else 1
    ∀ n : ℕ,
      (∀ j : ℤ, j ≤ 0 → L.toGCA^[n] cL j = L.toGCA^[n] c j) ∧
      (∀ j : ℤ, 0 < j → L.toGCA^[n] cL j = 1) := by
  intro cL n
  induction n with
  | zero =>
    refine ⟨fun j hj ↦ by simp [cL, hj], fun j hj ↦ by simp [cL, not_le.mpr hj]⟩
  | succ n ih =>
    rcases ih with ⟨ihL, ihR⟩
    have hagree_left : ∀ j : ℤ, j ≤ (ρ : ℤ) → L.toGCA^[n] cL j = L.toGCA^[n] c j := fun j hj ↦ by
      by_cases hj0 : j ≤ 0
      · exact ihL j hj0
      · have hpos : 0 < j := not_le.mp hj0
        rw [ihR j hpos, hzero n j (abs_le.mpr ⟨by omega, hj⟩)]
    have hagree_right : ∀ j : ℤ, -(ρ : ℤ) ≤ j → L.toGCA^[n] cL j = 1 := fun j hj ↦ by
      by_cases hj0 : j ≤ 0
      · rw [ihL j hj0, hzero n j (abs_le.mpr ⟨hj, by omega⟩)]
      · exact ihR j (not_le.mp hj0)
    refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
    · rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      apply GCA.localGCA_eq_of_agree L
      intro t ht
      rw [abs_le] at ht
      exact hagree_left t (by omega)
    · rw [Function.iterate_succ_apply']
      have heq : L.toGCA (L.toGCA^[n] cL) j = L.toGCA 1 j := by
        apply GCA.localGCA_eq_of_agree L
        intro t ht
        rw [abs_le] at ht
        exact hagree_right t (by omega)
      rw [heq, map_one]; rfl

/-- Two-sided half-line splitting lemma for an injective GCA `F` with `r = max ρ(F) ρ(F⁻¹)`. -/
private theorem leftHalf_zpow_eq [Finite G] (F : GCA G) (hinj : Function.Injective F)
    {r : ℕ}
    (hF_rad : ∀ (c₁ c₂ : ℤ → G) (i : ℤ),
      (∀ j : ℤ, |j - i| ≤ r → c₁ j = c₂ j) → F c₁ i = F c₂ i)
    (hFinv_rad : ∀ (c₁ c₂ : ℤ → G) (i : ℤ),
      (∀ j : ℤ, |j - i| ≤ r → c₁ j = c₂ j) →
        F.invOfInjective hinj c₁ i = F.invOfInjective hinj c₂ i)
    {c : ℤ → G} (hzero : ∀ n : ℤ, ∀ j : ℤ, |j| ≤ r → F.zpow hinj n c j = 1) :
    let cL : ℤ → G := fun j ↦ if j ≤ 0 then c j else 1
    ∀ n : ℤ,
      (∀ j : ℤ, j ≤ 0 → F.zpow hinj n cL j = F.zpow hinj n c j) ∧
      (∀ j : ℤ, 0 < j → F.zpow hinj n cL j = 1) := by
  intro cL n
  have hstep_fwd : ∀ (a b : ℤ → G),
      (∀ j : ℤ, |j| ≤ r → b j = 1) →
      (∀ j : ℤ, j ≤ 0 → a j = b j) → (∀ j : ℤ, 0 < j → a j = 1) →
      (∀ j : ℤ, j ≤ 0 → F a j = F b j) ∧ (∀ j : ℤ, 0 < j → F a j = 1) := by
    intro a b hb haL haR
    refine ⟨fun j hj ↦ hF_rad a b j fun t ht ↦ ?_, fun j hj ↦ ?_⟩
    · rw [abs_le] at ht
      by_cases ht0 : t ≤ 0
      · exact haL t ht0
      · rw [haR t (not_le.mp ht0), hb t (abs_le.mpr ⟨by omega, by omega⟩)]
    · have h1 : F a j = F 1 j := hF_rad a 1 j fun t ht ↦ by
        rw [abs_le] at ht
        by_cases ht0 : t ≤ 0
        · rw [haL t ht0, hb t (abs_le.mpr ⟨by omega, by omega⟩)]; rfl
        · exact haR t (not_le.mp ht0)
      rw [h1, map_one]; rfl
  have hstep_bwd : ∀ (a b : ℤ → G),
      (∀ j : ℤ, |j| ≤ r → b j = 1) →
      (∀ j : ℤ, j ≤ 0 → a j = b j) → (∀ j : ℤ, 0 < j → a j = 1) →
      (∀ j : ℤ, j ≤ 0 → F.invOfInjective hinj a j = F.invOfInjective hinj b j) ∧
      (∀ j : ℤ, 0 < j → F.invOfInjective hinj a j = 1) := by
    intro a b hb haL haR
    refine ⟨fun j hj ↦ hFinv_rad a b j fun t ht ↦ ?_, fun j hj ↦ ?_⟩
    · rw [abs_le] at ht
      by_cases ht0 : t ≤ 0
      · exact haL t ht0
      · rw [haR t (not_le.mp ht0), hb t (abs_le.mpr ⟨by omega, by omega⟩)]
    · have h1 : F.invOfInjective hinj a j = F.invOfInjective hinj 1 j :=
        hFinv_rad a 1 j fun t ht ↦ by
          rw [abs_le] at ht
          by_cases ht0 : t ≤ 0
          · rw [haL t ht0, hb t (abs_le.mpr ⟨by omega, by omega⟩)]; rfl
          · exact haR t (not_le.mp ht0)
      rw [h1, map_one]; rfl
  induction n with
  | zero =>
    refine ⟨fun j hj ↦ by simp [cL, hj], fun j hj ↦ by simp [cL, not_le.mpr hj]⟩
  | succ k ih =>
    have hadd : ∀ x : ℤ → G, F.zpow hinj ((k : ℤ) + 1) x = F (F.zpow hinj (k : ℤ) x) := fun x ↦ by
      rw [add_comm, F.zpow_add, F.zpow_one]
    simp only [hadd]
    exact hstep_fwd _ _ (hzero (k : ℤ)) ih.1 ih.2
  | pred k ih =>
    have hsub : ∀ x : ℤ → G,
        F.zpow hinj (-(k : ℤ) - 1) x = F.invOfInjective hinj (F.zpow hinj (-(k : ℤ)) x) :=
      fun x ↦ by
        rw [show -(k : ℤ) - 1 = (-1 : ℤ) + (-(k : ℤ)) by omega, F.zpow_add, F.zpow_neg_one]
    simp only [hsub]
    exact hstep_bwd _ _ (hzero (-(k : ℤ))) ih.1 ih.2

namespace GCA

/-- **Remark 1** (`main.tex:555-566`, `exp_vs_front`):
for an injective GCA `F` on a finite group `G` and any `k : ℤ`, `F` is expansive if and only if
every left front in `L(k)` eventually moves past `k` and every right front in `R(k)` eventually
moves before `k` under integer iterates of `F`. -/
theorem isExpansive_iff_front [Finite G] (F : GCA G) (hinj : Function.Injective F) (k : ℤ) :
    F.IsExpansive ↔
      (∀ c ∈ LeftFront G k, ∃ n : ℤ, (k : WithBot ℤ) < leftPos (F.zpow hinj n c)) ∧
      (∀ c ∈ RightFront G k, ∃ n : ℤ, rightPos (F.zpow hinj n c) < (k : WithTop ℤ)) := by
  constructor
  · intro hexp
    obtain ⟨M, hM⟩ := (F.isExpansive_iff_exists_window_zpow hinj).mp hexp
    refine ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩
    · let z : ℤ := k + (M : ℤ) + 1
      let c' : ℤ → G := shiftZ z c
      have hc'ne : c' ≠ 1 := fun h1 ↦ hc.1 (by
        have := congrFun h1 (-(M : ℤ) - 1)
        simp only [c', shiftZ_apply, Pi.one_apply] at this
        have harg : -(M : ℤ) - 1 + z = k := by omega
        rwa [harg] at this)
      have hex : ∃ n : ℤ, ∃ j : ℤ, |j| ≤ M ∧ F.zpow hinj n c' j ≠ 1 := by
        by_contra h
        push Not at h
        exact hc'ne (hM c' h)
      obtain ⟨n, j, hj, hjne⟩ := hex
      refine ⟨n, ?_⟩
      rw [leftPos_gt_iff_of_isRightZero ((F.zpow hinj n).isRightZero_map ⟨k, hc.2⟩)]
      refine ⟨j + z, ?_, ?_⟩
      · have := abs_le.mp hj; omega
      · have hsh : F.zpow hinj n c' j = F.zpow hinj n c (j + z) := by
          dsimp only [c']
          rw [(F.zpow hinj n).map_shiftZ, shiftZ_apply]
        rwa [← hsh]
    · let z : ℤ := k - (M : ℤ) - 1
      let c' : ℤ → G := shiftZ z c
      have hc'ne : c' ≠ 1 := fun h1 ↦ hc.1 (by
        have := congrFun h1 ((M : ℤ) + 1)
        simp only [c', shiftZ_apply, Pi.one_apply] at this
        have harg : (M : ℤ) + 1 + z = k := by omega
        rwa [harg] at this)
      have hex : ∃ n : ℤ, ∃ j : ℤ, |j| ≤ M ∧ F.zpow hinj n c' j ≠ 1 := by
        by_contra h
        push Not at h
        exact hc'ne (hM c' h)
      obtain ⟨n, j, hj, hjne⟩ := hex
      refine ⟨n, ?_⟩
      rw [rightPos_lt_iff_of_isLeftZero ((F.zpow hinj n).isLeftZero_map ⟨k, hc.2⟩)]
      refine ⟨j + z, ?_, ?_⟩
      · have := abs_le.mp hj; omega
      · have hsh : F.zpow hinj n c' j = F.zpow hinj n c (j + z) := by
          dsimp only [c']
          rw [(F.zpow hinj n).map_shiftZ, shiftZ_apply]
        rwa [← hsh]
  · rintro ⟨hL_k, hR_k⟩
    -- Lift `hL_k` and `hR_k` to arbitrary `k' : ℤ` by shift-commutativity.
    have hL : ∀ k' : ℤ, ∀ c ∈ LeftFront G k',
        ∃ n : ℤ, (k' : WithBot ℤ) < leftPos (F.zpow hinj n c) := by
      intro k' c hc
      have hsc : shiftZ (k' - k) c ∈ LeftFront G k := by
        rw [shiftZ_mem_leftFront_iff]; simpa using hc
      obtain ⟨n, hn⟩ := hL_k _ hsc
      rw [leftPos_gt_iff_of_isRightZero ((F.zpow hinj n).isRightZero_map ⟨k, hsc.2⟩)] at hn
      obtain ⟨j, hkj, hjne⟩ := hn
      rw [(F.zpow hinj n).map_shiftZ, shiftZ_apply] at hjne
      refine ⟨n, ?_⟩
      rw [leftPos_gt_iff_of_isRightZero ((F.zpow hinj n).isRightZero_map ⟨k', hc.2⟩)]
      exact ⟨j + (k' - k), by omega, hjne⟩
    have hR : ∀ k' : ℤ, ∀ c ∈ RightFront G k',
        ∃ n : ℤ, rightPos (F.zpow hinj n c) < (k' : WithTop ℤ) := by
      intro k' c hc
      have hsc : shiftZ (k' - k) c ∈ RightFront G k := by
        rw [shiftZ_mem_rightFront_iff]; simpa using hc
      obtain ⟨n, hn⟩ := hR_k _ hsc
      rw [rightPos_lt_iff_of_isLeftZero ((F.zpow hinj n).isLeftZero_map ⟨k, hsc.2⟩)] at hn
      obtain ⟨j, hjk, hjne⟩ := hn
      rw [(F.zpow hinj n).map_shiftZ, shiftZ_apply] at hjne
      refine ⟨n, ?_⟩
      rw [rightPos_lt_iff_of_isLeftZero ((F.zpow hinj n).isLeftZero_map ⟨k', hc.2⟩)]
      exact ⟨j + (k' - k), by omega, hjne⟩
    obtain ⟨ρ₁, L₁, hL₁⟩ := F.exists_localGCA
    obtain ⟨ρ₂, L₂, hL₂⟩ := (F.invOfInjective hinj).exists_localGCA
    let r : ℕ := max ρ₁ ρ₂
    have hF_rad : ∀ (c₁ c₂ : ℤ → G) (i : ℤ),
        (∀ j : ℤ, |j - i| ≤ r → c₁ j = c₂ j) → F c₁ i = F c₂ i := fun c₁ c₂ i h ↦ by
      rw [← hL₁]
      exact localGCA_eq_of_agree L₁ fun j hj ↦ h j (le_trans hj (by exact_mod_cast le_max_left _ _))
    have hFinv_rad : ∀ (c₁ c₂ : ℤ → G) (i : ℤ),
        (∀ j : ℤ, |j - i| ≤ r → c₁ j = c₂ j) →
          F.invOfInjective hinj c₁ i = F.invOfInjective hinj c₂ i := fun c₁ c₂ i h ↦ by
      rw [← hL₂]
      exact localGCA_eq_of_agree L₂ fun j hj ↦
        h j (le_trans hj (by exact_mod_cast le_max_right _ _))
    rw [F.isExpansive_iff_exists_window_zpow hinj]
    refine ⟨r, fun c hc ↦ ?_⟩
    by_contra hne
    -- Either `c` has a nonzero entry at some `i ≤ 0` or at some `i > 0`.
    have hex : ∃ i : ℤ, c i ≠ 1 := by
      by_contra h; push Not at h; exact hne (funext h)
    obtain ⟨i₀, hi₀⟩ := hex
    by_cases hle0 : i₀ ≤ 0
    · -- Use the left half `cL`.
      let cL : ℤ → G := fun j ↦ if j ≤ 0 then c j else 1
      have hsplit := leftHalf_zpow_eq F hinj hF_rad hFinv_rad hc
      have hcL_ne : cL ≠ 1 := fun h1 ↦ hi₀ (by
        have := congrFun h1 i₀
        simpa [cL, hle0] using this)
      -- Maximize the front position `k_n` of `F^n(cL)` (all bounded above by `0`).
      have hall_front : ∀ n : ℤ, ∃ k' : ℤ, F.zpow hinj n cL ∈ LeftFront G k' ∧ k' ≤ 0 := by
        intro n
        have hne_n : F.zpow hinj n cL ≠ 1 := fun h1 ↦
          hcL_ne (F.zpow_injective hinj n (by rw [h1, map_one]))
        obtain ⟨k', hk'⟩ := exists_mem_leftFront_of_isRightZero ⟨0, (hsplit n).2⟩ hne_n
        refine ⟨k', hk', ?_⟩
        by_contra hgt
        exact hk'.1 ((hsplit n).2 k' (not_le.mp hgt))
      -- Find `n₀` maximizing `k' ≤ 0`, i.e. minimizing `(-k').toNat`.
      have hex_nat : ∃ d : ℕ, ∃ n : ℤ, F.zpow hinj n cL ∈ LeftFront G (-(d : ℤ)) := by
        obtain ⟨k', hk', hk'0⟩ := hall_front 0
        refine ⟨(-k').toNat, 0, ?_⟩
        have heq : -((-k').toNat : ℤ) = k' := by omega
        rwa [heq]
      classical
      let d₀ := Nat.find hex_nat
      obtain ⟨n₀, hn₀⟩ := Nat.find_spec hex_nat
      obtain ⟨m, hm⟩ := hL (-(d₀ : ℤ)) (F.zpow hinj n₀ cL) hn₀
      rw [← F.zpow_add] at hm
      obtain ⟨k', hk', hk'0⟩ := hall_front (m + n₀)
      rw [leftPos_eq_coe_of_mem hk', WithBot.coe_lt_coe] at hm
      have hd'_lt : (-k').toNat < d₀ := by omega
      have hcontra := Nat.find_min hex_nat hd'_lt
      apply hcontra
      refine ⟨m + n₀, ?_⟩
      have heq : -((-k').toNat : ℤ) = k' := by omega
      rwa [heq]
    · -- Symmetric right half via spatial reflection!
      let cR : ℤ → G := fun j ↦ if 0 ≤ j then c j else 1
      have hrev_zero : ∀ n : ℤ, ∀ j : ℤ, |j| ≤ r →
          F.reflect.zpow (F.reflect_injective_iff.mpr hinj) n (reflectConfig c) j = 1 := by
        intro n j hj
        rw [F.reflect_zpow hinj, reflectConfig_apply, reflectConfig_involutive]
        exact hc n (-j) (by rwa [abs_neg])
      have hFr_rad : ∀ (c₁ c₂ : ℤ → G) (i : ℤ),
          (∀ j : ℤ, |j - i| ≤ r → c₁ j = c₂ j) → F.reflect c₁ i = F.reflect c₂ i :=
        fun c₁ c₂ i h ↦ by
          rw [GCA.reflect_apply, GCA.reflect_apply]
          apply hF_rad
          intro j hj
          exact h (-j) (by rw [abs_le] at hj ⊢; omega)
      have hFrinv_rad : ∀ (c₁ c₂ : ℤ → G) (i : ℤ),
          (∀ j : ℤ, |j - i| ≤ r → c₁ j = c₂ j) →
            F.reflect.invOfInjective (F.reflect_injective_iff.mpr hinj) c₁ i =
            F.reflect.invOfInjective (F.reflect_injective_iff.mpr hinj) c₂ i := by
        intro c₁ c₂ i h
        have hinv_eq : ∀ x, F.reflect.invOfInjective (F.reflect_injective_iff.mpr hinj) x =
            reflectConfig (F.invOfInjective hinj (reflectConfig x)) := fun x ↦ by
          simpa using F.reflect_zpow hinj (-1) x
        rw [hinv_eq, hinv_eq, reflectConfig_apply, reflectConfig_apply]
        apply hFinv_rad
        intro j hj
        exact h (-j) (by rw [abs_le] at hj ⊢; omega)
      have hsplit := leftHalf_zpow_eq F.reflect (F.reflect_injective_iff.mpr hinj)
        hFr_rad hFrinv_rad hrev_zero
      let cL' : ℤ → G := fun j ↦ if j ≤ 0 then reflectConfig c j else 1
      have hcL'_ne : cL' ≠ 1 := fun h1 ↦ hi₀ (by
        have := congrFun h1 (-i₀)
        have hle : -i₀ ≤ 0 := by omega
        simpa [cL', hle] using this)
      have hall_front : ∀ n : ℤ, ∃ k' : ℤ,
          F.reflect.zpow (F.reflect_injective_iff.mpr hinj) n cL' ∈ LeftFront G k' ∧ k' ≤ 0 := by
        intro n
        have hne_n : F.reflect.zpow (F.reflect_injective_iff.mpr hinj) n cL' ≠ 1 := fun h1 ↦
          hcL'_ne (F.reflect.zpow_injective (F.reflect_injective_iff.mpr hinj) n
            (by rw [h1, map_one]))
        obtain ⟨k', hk'⟩ := exists_mem_leftFront_of_isRightZero ⟨0, (hsplit n).2⟩ hne_n
        refine ⟨k', hk', ?_⟩
        by_contra hgt
        exact hk'.1 ((hsplit n).2 k' (not_le.mp hgt))
      have hex_nat : ∃ d : ℕ, ∃ n : ℤ,
          F.reflect.zpow (F.reflect_injective_iff.mpr hinj) n cL' ∈ LeftFront G (-(d : ℤ)) := by
        obtain ⟨k', hk', hk'0⟩ := hall_front 0
        refine ⟨(-k').toNat, 0, ?_⟩
        have heq : -((-k').toNat : ℤ) = k' := by omega
        rwa [heq]
      classical
      let d₀ := Nat.find hex_nat
      obtain ⟨n₀, hn₀⟩ := Nat.find_spec hex_nat
      let y := F.reflect.zpow (F.reflect_injective_iff.mpr hinj) n₀ cL'
      have hyR : reflectConfig y ∈ RightFront G (d₀ : ℤ) := by
        rw [← reflectConfig_mem_leftFront_iff, reflectConfig_involutive]
        exact hn₀
      obtain ⟨m, hm⟩ := hR (d₀ : ℤ) (reflectConfig y) hyR
      rw [rightPos_lt_iff_of_isLeftZero ((F.zpow hinj m).isLeftZero_map ⟨d₀, hyR.2⟩)] at hm
      obtain ⟨j, hjlt, hjne⟩ := hm
      have hmove : WithBot.some (-(d₀ : ℤ)) <
          leftPos (F.reflect.zpow (F.reflect_injective_iff.mpr hinj) (m + n₀) cL') := by
        rw [F.reflect.zpow_add]
        rw [leftPos_gt_iff_of_isRightZero ((F.reflect.zpow _ m).isRightZero_map ⟨-(d₀ : ℤ), hn₀.2⟩)]
        refine ⟨-j, by omega, ?_⟩
        rw [F.reflect_zpow hinj, reflectConfig_apply, neg_neg]
        exact hjne
      obtain ⟨k', hk', hk'0⟩ := hall_front (m + n₀)
      rw [leftPos_eq_coe_of_mem hk', WithBot.coe_lt_coe] at hmove
      have hd'_lt : (-k').toNat < d₀ := by omega
      apply Nat.find_min hex_nat hd'_lt
      refine ⟨m + n₀, ?_⟩
      have heq : -((-k').toNat : ℤ) = k' := by omega
      rwa [heq]

/-- **Remark 1 (Positive expansivity counterpart)** (`main.tex:567-568`):
for any (possibly non-injective) GCA `F` on a group `G` and any `k : ℤ`, `F` is positively
expansive iff every left front in `L(k)` moves past `k` and every right front in `R(k)` moves
before `k` under some `n : ℕ`. -/
theorem isPositivelyExpansive_iff_front (F : GCA G) (k : ℤ) :
    F.IsPositivelyExpansive ↔
      (∀ c ∈ LeftFront G k, ∃ n : ℕ, (k : WithBot ℤ) < leftPos (F^[n] c)) ∧
      (∀ c ∈ RightFront G k, ∃ n : ℕ, rightPos (F^[n] c) < (k : WithTop ℤ)) := by
  constructor
  · intro hpe
    obtain ⟨M, hM⟩ := F.isPositivelyExpansive_iff_exists_window.mp hpe
    refine ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩
    · let z : ℤ := k + (M : ℤ) + 1
      let c' : ℤ → G := shiftZ z c
      have hc'ne : c' ≠ 1 := fun h1 ↦ hc.1 (by
        have := congrFun h1 (-(M : ℤ) - 1)
        simp only [c', shiftZ_apply, Pi.one_apply] at this
        have harg : -(M : ℤ) - 1 + z = k := by omega
        rwa [harg] at this)
      have hex : ∃ n : ℕ, ∃ j : ℤ, |j| ≤ M ∧ F^[n] c' j ≠ 1 := by
        by_contra h; push Not at h; exact hc'ne (hM c' h)
      obtain ⟨n, j, hj, hjne⟩ := hex
      refine ⟨n, ?_⟩
      rw [leftPos_gt_iff_of_isRightZero (F.isRightZero_iterate n ⟨k, hc.2⟩)]
      refine ⟨j + z, ?_, ?_⟩
      · have := abs_le.mp hj; omega
      · have hsh : F^[n] c' j = F^[n] c (j + z) := by
          dsimp only [c']
          rw [← F.pow_apply, (F.pow n).map_shiftZ, F.pow_apply, shiftZ_apply]
        rwa [← hsh]
    · let z : ℤ := k - (M : ℤ) - 1
      let c' : ℤ → G := shiftZ z c
      have hc'ne : c' ≠ 1 := fun h1 ↦ hc.1 (by
        have := congrFun h1 ((M : ℤ) + 1)
        simp only [c', shiftZ_apply, Pi.one_apply] at this
        have harg : (M : ℤ) + 1 + z = k := by omega
        rwa [harg] at this)
      have hex : ∃ n : ℕ, ∃ j : ℤ, |j| ≤ M ∧ F^[n] c' j ≠ 1 := by
        by_contra h; push Not at h; exact hc'ne (hM c' h)
      obtain ⟨n, j, hj, hjne⟩ := hex
      refine ⟨n, ?_⟩
      rw [rightPos_lt_iff_of_isLeftZero (F.isLeftZero_iterate n ⟨k, hc.2⟩)]
      refine ⟨j + z, ?_, ?_⟩
      · have := abs_le.mp hj; omega
      · have hsh : F^[n] c' j = F^[n] c (j + z) := by
          dsimp only [c']
          rw [← F.pow_apply, (F.pow n).map_shiftZ, F.pow_apply, shiftZ_apply]
        rwa [← hsh]
  · rintro ⟨hL_k, hR_k⟩
    have hL : ∀ k' : ℤ, ∀ c ∈ LeftFront G k',
        ∃ n : ℕ, (k' : WithBot ℤ) < leftPos (F^[n] c) := by
      intro k' c hc
      have hsc : shiftZ (k' - k) c ∈ LeftFront G k := by
        rw [shiftZ_mem_leftFront_iff]; simpa using hc
      obtain ⟨n, hn⟩ := hL_k _ hsc
      rw [leftPos_gt_iff_of_isRightZero (F.isRightZero_iterate n ⟨k, hsc.2⟩)] at hn
      obtain ⟨j, hkj, hjne⟩ := hn
      rw [← F.pow_apply, (F.pow n).map_shiftZ, F.pow_apply, shiftZ_apply] at hjne
      refine ⟨n, ?_⟩
      rw [leftPos_gt_iff_of_isRightZero (F.isRightZero_iterate n ⟨k', hc.2⟩)]
      exact ⟨j + (k' - k), by omega, hjne⟩
    have hR : ∀ k' : ℤ, ∀ c ∈ RightFront G k',
        ∃ n : ℕ, rightPos (F^[n] c) < (k' : WithTop ℤ) := by
      intro k' c hc
      have hsc : shiftZ (k' - k) c ∈ RightFront G k := by
        rw [shiftZ_mem_rightFront_iff]; simpa using hc
      obtain ⟨n, hn⟩ := hR_k _ hsc
      rw [rightPos_lt_iff_of_isLeftZero (F.isLeftZero_iterate n ⟨k, hsc.2⟩)] at hn
      obtain ⟨j, hjk, hjne⟩ := hn
      rw [← F.pow_apply, (F.pow n).map_shiftZ, F.pow_apply, shiftZ_apply] at hjne
      refine ⟨n, ?_⟩
      rw [rightPos_lt_iff_of_isLeftZero (F.isLeftZero_iterate n ⟨k', hc.2⟩)]
      exact ⟨j + (k' - k), by omega, hjne⟩
    obtain ⟨ρ, L, rfl⟩ := F.exists_localGCA
    rw [L.toGCA.isPositivelyExpansive_iff_exists_window]
    refine ⟨ρ, fun c hc ↦ ?_⟩
    by_contra hne
    have hex : ∃ i : ℤ, c i ≠ 1 := by
      by_contra h; push Not at h; exact hne (funext h)
    obtain ⟨i₀, hi₀⟩ := hex
    by_cases hle0 : i₀ ≤ 0
    · let cL : ℤ → G := fun j ↦ if j ≤ 0 then c j else 1
      have hsplit := leftHalf_iterate_eq L hc
      have hcL_ne : cL ≠ 1 := fun h1 ↦ hi₀ (by
        have := congrFun h1 i₀; simpa [cL, hle0] using this)
      have hex_nat : ∃ d : ℕ, ∃ n : ℕ, L.toGCA^[n] cL ∈ LeftFront G (-(d : ℤ)) := by
        obtain ⟨k', hk'⟩ := exists_mem_leftFront_of_isRightZero ⟨0, (hsplit 0).2⟩ hcL_ne
        have hk'0 : k' ≤ 0 := by
          by_contra hgt; exact hk'.1 ((hsplit 0).2 k' (not_le.mp hgt))
        refine ⟨(-k').toNat, 0, ?_⟩
        have heq : -((-k').toNat : ℤ) = k' := by omega
        rw [heq]
        exact hk'
      classical
      let d₀ := Nat.find hex_nat
      obtain ⟨n₀, hn₀⟩ := Nat.find_spec hex_nat
      obtain ⟨m, hm⟩ := hL (-(d₀ : ℤ)) (L.toGCA^[n₀] cL) hn₀
      rw [← Function.iterate_add_apply] at hm
      have hrz : IsRightZero cL := ⟨0, (hsplit 0).2⟩
      rw [leftPos_gt_iff_of_isRightZero (L.toGCA.isRightZero_iterate (m + n₀) hrz)] at hm
      obtain ⟨j, hjgt, hjne⟩ := hm
      have hne_mn : L.toGCA^[m + n₀] cL ≠ 1 := fun h1 ↦ hjne (congrFun h1 j)
      obtain ⟨k', hk'⟩ := exists_mem_leftFront_of_isRightZero ⟨0, (hsplit (m + n₀)).2⟩ hne_mn
      have hk'0 : k' ≤ 0 := by
        by_contra hgt; exact hk'.1 ((hsplit (m + n₀)).2 k' (not_le.mp hgt))
      have hk'_gt : -(d₀ : ℤ) < k' := by
        by_contra hle
        exact hjne (hk'.2 j (lt_of_le_of_lt (not_lt.mp hle) hjgt))
      have hd'_lt : (-k').toNat < d₀ := by omega
      apply Nat.find_min hex_nat hd'_lt
      refine ⟨m + n₀, ?_⟩
      have heq : -((-k').toNat : ℤ) = k' := by omega
      rwa [heq]
    · -- Symmetric right half via reflection.
      let Lr : LocalGCA G ρ :=
        { localRule := L.localRule.comp
            { toFun := fun w k ↦ w ⟨2 * ρ - k, by omega⟩
              map_one' := rfl
              map_mul' := fun _ _ ↦ rfl } }
      have hLr : Lr.toGCA = L.toGCA.reflect := by
        ext x i
        rw [GCA.coe_toMonoidHom, GCA.coe_toMonoidHom, LocalGCA.toGCA_apply, GCA.reflect_apply,
          LocalGCA.toGCA_apply]
        change L.localRule (fun k ↦ LocalGCA.window ρ x i ⟨2 * ρ - k, by omega⟩) =
          L.localRule (LocalGCA.window ρ (reflectConfig x) (-i))
        congr 1
        ext j
        simp only [LocalGCA.window_apply, reflectConfig_apply]
        have hj : (j : ℤ) < 2 * ρ + 1 := by exact_mod_cast j.isLt
        exact congrArg x (by omega)
      have hc_rev : ∀ n : ℕ, ∀ j : ℤ, |j| ≤ ρ → Lr.toGCA^[n] (reflectConfig c) j = 1 := by
        intro n j hj
        rw [hLr, L.toGCA.reflect_iterate, reflectConfig_apply, reflectConfig_involutive]
        exact hc n (-j) (by rwa [abs_neg])
      have hsplit := leftHalf_iterate_eq Lr hc_rev
      let cL' : ℤ → G := fun j ↦ if j ≤ 0 then reflectConfig c j else 1
      have hcL'_ne : cL' ≠ 1 := fun h1 ↦ hi₀ (by
        have := congrFun h1 (-i₀); have hle : -i₀ ≤ 0 := by omega
        simpa [cL', hle] using this)
      have hex_nat : ∃ d : ℕ, ∃ n : ℕ, Lr.toGCA^[n] cL' ∈ LeftFront G (-(d : ℤ)) := by
        obtain ⟨k', hk'⟩ := exists_mem_leftFront_of_isRightZero ⟨0, (hsplit 0).2⟩ hcL'_ne
        have hk'0 : k' ≤ 0 := by
          by_contra hgt; exact hk'.1 ((hsplit 0).2 k' (not_le.mp hgt))
        refine ⟨(-k').toNat, 0, ?_⟩
        have heq : -((-k').toNat : ℤ) = k' := by omega
        rw [heq]
        exact hk'
      classical
      let d₀ := Nat.find hex_nat
      obtain ⟨n₀, hn₀⟩ := Nat.find_spec hex_nat
      let y := Lr.toGCA^[n₀] cL'
      have hyR : reflectConfig y ∈ RightFront G (d₀ : ℤ) := by
        rw [← reflectConfig_mem_leftFront_iff, reflectConfig_involutive]
        exact hn₀
      obtain ⟨m, hm⟩ := hR (d₀ : ℤ) (reflectConfig y) hyR
      rw [rightPos_lt_iff_of_isLeftZero (L.toGCA.isLeftZero_iterate m ⟨d₀, hyR.2⟩)] at hm
      obtain ⟨j, hjlt, hjne⟩ := hm
      have hstep_eq : Lr.toGCA^[m + n₀] cL' (-j) = L.toGCA^[m] (reflectConfig y) j := by
        rw [Function.iterate_add_apply]
        change Lr.toGCA^[m] y (-j) = _
        rw [hLr, L.toGCA.reflect_iterate, reflectConfig_apply, neg_neg]
      have hne_mn : Lr.toGCA^[m + n₀] cL' ≠ 1 := fun h1 ↦ hjne (by
        rw [← hstep_eq, h1]; rfl)
      obtain ⟨k', hk'⟩ := exists_mem_leftFront_of_isRightZero ⟨0, (hsplit (m + n₀)).2⟩ hne_mn
      have hk'0 : k' ≤ 0 := by
        by_contra hgt; exact hk'.1 ((hsplit (m + n₀)).2 k' (not_le.mp hgt))
      have hk'_gt : -(d₀ : ℤ) < k' := by
        by_contra hle
        have hval : Lr.toGCA^[m + n₀] cL' (-j) = 1 := hk'.2 (-j) (by omega)
        rw [hstep_eq] at hval
        exact hjne hval
      have hd'_lt : (-k').toNat < d₀ := by omega
      apply Nat.find_min hex_nat hd'_lt
      refine ⟨m + n₀, ?_⟩
      have heq : -((-k').toNat : ℤ) = k' := by omega
      rwa [heq]

/-! ### Lemma 1 (`lyapunov`, `main.tex:587-630`) -/

/-- **Lemma 1** (`main.tex:587-630`, `lyapunov`):
an injective GCA `F` on a finite group `G` is expansive if and only if there exists `k_F > 0`
such that every left front in `L(k)` moves past `k` and every right front in `R(k)` moves
before `k` within `n ∈ [-k_F, k_F]`. -/
theorem isExpansive_iff_exists_uniform_front_bound [Finite G] (F : GCA G)
    (hinj : Function.Injective F) (k : ℤ) :
    F.IsExpansive ↔
      ∃ kF : ℕ, 0 < kF ∧
        (∀ c ∈ LeftFront G k,
          ∃ n : ℤ, |n| ≤ kF ∧ (k : WithBot ℤ) < leftPos (F.zpow hinj n c)) ∧
        (∀ c ∈ RightFront G k,
          ∃ n : ℤ, |n| ≤ kF ∧ rightPos (F.zpow hinj n c) < (k : WithTop ℤ)) := by
  let : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  have : CompactSpace (ℤ → G) := Pi.compactSpace
  constructor
  · intro hexp
    obtain ⟨hL, hR⟩ := (F.isExpansive_iff_front hinj k).mp hexp
    -- `LeftFront G k` is closed in the compact space `ℤ → G`, hence compact.
    have hL_closed : IsClosed (LeftFront G k) := by
      have hset : LeftFront G k =
          ((fun c : ℤ → G ↦ c k) ⁻¹' { g : G | g ≠ 1 }) ∩
          ⋂ i : { i : ℤ // k < i }, (fun c : ℤ → G ↦ c i.1) ⁻¹' {1} := by
        ext c; simp [LeftFront]
      rw [hset]
      refine ((isClosed_discrete _).preimage (continuous_apply k)).inter
        (isClosed_iInter fun i ↦ (isClosed_discrete {1}).preimage (continuous_apply i.1))
    let UL : ℕ → Set (ℤ → G) := fun m ↦
      ⋃ n : { n : ℤ // |n| ≤ m }, ⋃ j : { j : ℤ // k < j },
        (fun c : ℤ → G ↦ F.zpow hinj n.1 c j.1) ⁻¹' { g : G | g ≠ 1 }
    have hUL_open : ∀ m, IsOpen (UL m) := fun m ↦
      isOpen_iUnion fun n ↦ isOpen_iUnion fun j ↦
        (isOpen_discrete _).preimage
          ((continuous_apply j.1).comp (F.zpow hinj n.1).continuous_toFun)
    have hUL_mono : Monotone UL := fun m₁ m₂ hle c hc ↦ by
      simp only [UL, mem_iUnion, mem_preimage, Set.mem_ofPred_eq, Subtype.exists] at hc ⊢
      obtain ⟨n, hn, j, hj, hne⟩ := hc
      exact ⟨n, le_trans hn (by exact_mod_cast hle), j, hj, hne⟩
    have hUL_cov : LeftFront G k ⊆ ⋃ m : ℕ, UL m := fun c hc ↦ by
      obtain ⟨n, hn⟩ := hL c hc
      rw [leftPos_gt_iff_of_isRightZero ((F.zpow hinj n).isRightZero_map ⟨k, hc.2⟩)] at hn
      obtain ⟨j, hkj, hjne⟩ := hn
      simp only [UL, mem_iUnion, mem_preimage, Set.mem_ofPred_eq, Subtype.exists]
      exact ⟨n.natAbs, n, by rw [Int.natCast_natAbs], j, hkj, hjne⟩
    obtain ⟨m₁, hm₁⟩ :=
      hL_closed.isCompact.elim_directed_cover UL hUL_open hUL_cov hUL_mono.directed_le
    -- Similarly `RightFront G k` is closed, hence compact.
    have hR_closed : IsClosed (RightFront G k) := by
      have hset : RightFront G k =
          ((fun c : ℤ → G ↦ c k) ⁻¹' { g : G | g ≠ 1 }) ∩
          ⋂ i : { i : ℤ // i < k }, (fun c : ℤ → G ↦ c i.1) ⁻¹' {1} := by
        ext c; simp [RightFront]
      rw [hset]
      refine ((isClosed_discrete _).preimage (continuous_apply k)).inter
        (isClosed_iInter fun i ↦ (isClosed_discrete {1}).preimage (continuous_apply i.1))
    let UR : ℕ → Set (ℤ → G) := fun m ↦
      ⋃ n : { n : ℤ // |n| ≤ m }, ⋃ j : { j : ℤ // j < k },
        (fun c : ℤ → G ↦ F.zpow hinj n.1 c j.1) ⁻¹' { g : G | g ≠ 1 }
    have hUR_open : ∀ m, IsOpen (UR m) := fun m ↦
      isOpen_iUnion fun n ↦ isOpen_iUnion fun j ↦
        (isOpen_discrete _).preimage
          ((continuous_apply j.1).comp (F.zpow hinj n.1).continuous_toFun)
    have hUR_mono : Monotone UR := fun m₁ m₂ hle c hc ↦ by
      simp only [UR, mem_iUnion, mem_preimage, Set.mem_ofPred_eq, Subtype.exists] at hc ⊢
      obtain ⟨n, hn, j, hj, hne⟩ := hc
      exact ⟨n, le_trans hn (by exact_mod_cast hle), j, hj, hne⟩
    have hUR_cov : RightFront G k ⊆ ⋃ m : ℕ, UR m := fun c hc ↦ by
      obtain ⟨n, hn⟩ := hR c hc
      rw [rightPos_lt_iff_of_isLeftZero ((F.zpow hinj n).isLeftZero_map ⟨k, hc.2⟩)] at hn
      obtain ⟨j, hjk, hjne⟩ := hn
      simp only [UR, mem_iUnion, mem_preimage, Set.mem_ofPred_eq, Subtype.exists]
      exact ⟨n.natAbs, n, by rw [Int.natCast_natAbs], j, hjk, hjne⟩
    obtain ⟨m₂, hm₂⟩ :=
      hR_closed.isCompact.elim_directed_cover UR hUR_open hUR_cov hUR_mono.directed_le
    refine ⟨max (max m₁ m₂) 1, by omega, fun c hc ↦ ?_, fun c hc ↦ ?_⟩
    · have hmem := hm₁ hc
      simp only [UL, mem_iUnion, mem_preimage, Set.mem_ofPred_eq, Subtype.exists] at hmem
      obtain ⟨n, hn, j, hkj, hjne⟩ := hmem
      refine ⟨n, le_trans hn
        (by exact_mod_cast le_trans (le_max_left m₁ m₂) (le_max_left _ 1)), ?_⟩
      rw [leftPos_gt_iff_of_isRightZero ((F.zpow hinj n).isRightZero_map ⟨k, hc.2⟩)]
      exact ⟨j, hkj, hjne⟩
    · have hmem := hm₂ hc
      simp only [UR, mem_iUnion, mem_preimage, Set.mem_ofPred_eq, Subtype.exists] at hmem
      obtain ⟨n, hn, j, hjk, hjne⟩ := hmem
      refine ⟨n, le_trans hn
        (by exact_mod_cast le_trans (le_max_right m₁ m₂) (le_max_left _ 1)), ?_⟩
      rw [rightPos_lt_iff_of_isLeftZero ((F.zpow hinj n).isLeftZero_map ⟨k, hc.2⟩)]
      exact ⟨j, hjk, hjne⟩
  · rintro ⟨kF, _, hL, hR⟩
    rw [F.isExpansive_iff_front hinj k]
    exact ⟨fun c hc ↦ let ⟨n, _, hn⟩ := hL c hc; ⟨n, hn⟩,
      fun c hc ↦ let ⟨n, _, hn⟩ := hR c hc; ⟨n, hn⟩⟩

/-- Shift-invariant form of Lemma 1: one constant `kF > 0` works for all `k : ℤ`. -/
theorem exists_uniform_front_bound_forall [Finite G] (F : GCA G) (hinj : Function.Injective F)
    (hexp : F.IsExpansive) :
    ∃ kF : ℕ, 0 < kF ∧
      (∀ k : ℤ, ∀ c ∈ LeftFront G k,
        ∃ n : ℤ, |n| ≤ kF ∧ (k : WithBot ℤ) < leftPos (F.zpow hinj n c)) ∧
      (∀ k : ℤ, ∀ c ∈ RightFront G k,
        ∃ n : ℤ, |n| ≤ kF ∧ rightPos (F.zpow hinj n c) < (k : WithTop ℤ)) := by
  obtain ⟨kF, hkF, hL0, hR0⟩ := (F.isExpansive_iff_exists_uniform_front_bound hinj 0).mp hexp
  refine ⟨kF, hkF, fun k c hc ↦ ?_, fun k c hc ↦ ?_⟩
  · have hsc : shiftZ k c ∈ LeftFront G 0 := by rw [shiftZ_mem_leftFront_iff]; simpa using hc
    obtain ⟨n, hn, hpos⟩ := hL0 _ hsc
    rw [leftPos_gt_iff_of_isRightZero ((F.zpow hinj n).isRightZero_map ⟨0, hsc.2⟩)] at hpos
    obtain ⟨j, hj0, hjne⟩ := hpos
    rw [(F.zpow hinj n).map_shiftZ, shiftZ_apply] at hjne
    refine ⟨n, hn, ?_⟩
    rw [leftPos_gt_iff_of_isRightZero ((F.zpow hinj n).isRightZero_map ⟨k, hc.2⟩)]
    exact ⟨j + k, by omega, hjne⟩
  · have hsc : shiftZ k c ∈ RightFront G 0 := by rw [shiftZ_mem_rightFront_iff]; simpa using hc
    obtain ⟨n, hn, hpos⟩ := hR0 _ hsc
    rw [rightPos_lt_iff_of_isLeftZero ((F.zpow hinj n).isLeftZero_map ⟨0, hsc.2⟩)] at hpos
    obtain ⟨j, hj0, hjne⟩ := hpos
    rw [(F.zpow hinj n).map_shiftZ, shiftZ_apply] at hjne
    refine ⟨n, hn, ?_⟩
    rw [rightPos_lt_iff_of_isLeftZero ((F.zpow hinj n).isLeftZero_map ⟨k, hc.2⟩)]
    exact ⟨j + k, by omega, hjne⟩

/-! ### Definition 3 (`angular`), Lemma 2 (`l1`), and Lemma 3 (`noangular`) -/

/-- Definition 3 (`main.tex:635-637`, `angular`): `c ∈ L(k)` is a *lower angular configuration*
with respect to constant `kF` if `F^(-i)(c)_j = 1` for all `i ∈ {0, ..., kF}` and `j > k`. -/
def IsLowerAngular [Finite G] (F : GCA G) (hinj : Function.Injective F) (kF : ℕ)
    (c : ℤ → G) (k : ℤ) : Prop :=
  c ∈ LeftFront G k ∧ ∀ i : ℕ, i ≤ kF → ∀ j : ℤ, k < j → F.zpow hinj (-(i : ℤ)) c j = 1

theorem isLowerAngular_iff [Finite G] {F : GCA G} {hinj : Function.Injective F} {kF : ℕ}
    {c : ℤ → G} {k : ℤ} :
    IsLowerAngular F hinj kF c k ↔
      c ∈ LeftFront G k ∧ ∀ i : ℕ, i ≤ kF → ∀ j : ℤ, k < j → F.zpow hinj (-(i : ℤ)) c j = 1 := by
  rfl

/-- Definition 3 (`main.tex:638-639`, `angular`): `c ∈ L(k)` is an *upper angular configuration*
with respect to constant `kF` if `F^i(c)_j = 1` for all `i ∈ {0, ..., kF}` and `j > k`. -/
def IsUpperAngular [Finite G] (F : GCA G) (hinj : Function.Injective F) (kF : ℕ)
    (c : ℤ → G) (k : ℤ) : Prop :=
  c ∈ LeftFront G k ∧ ∀ i : ℕ, i ≤ kF → ∀ j : ℤ, k < j → F.zpow hinj (i : ℤ) c j = 1

theorem isUpperAngular_iff [Finite G] {F : GCA G} {hinj : Function.Injective F} {kF : ℕ}
    {c : ℤ → G} {k : ℤ} :
    IsUpperAngular F hinj kF c k ↔
      c ∈ LeftFront G k ∧ ∀ i : ℕ, i ≤ kF → ∀ j : ℤ, k < j → F.zpow hinj (i : ℤ) c j = 1 := by
  rfl

/-- Right-front lower angular configuration (`main.tex:642-643`). -/
def IsLowerAngularRight [Finite G] (F : GCA G) (hinj : Function.Injective F) (kF : ℕ)
    (c : ℤ → G) (k : ℤ) : Prop :=
  c ∈ RightFront G k ∧ ∀ i : ℕ, i ≤ kF → ∀ j : ℤ, j < k → F.zpow hinj (-(i : ℤ)) c j = 1

/-- Right-front upper angular configuration (`main.tex:642-643`). -/
def IsUpperAngularRight [Finite G] (F : GCA G) (hinj : Function.Injective F) (kF : ℕ)
    (c : ℤ → G) (k : ℤ) : Prop :=
  c ∈ RightFront G k ∧ ∀ i : ℕ, i ≤ kF → ∀ j : ℤ, j < k → F.zpow hinj (i : ℤ) c j = 1

/-- Helper: every iterate `F^n(c)` of a left front `c ∈ LeftFront G k` is a left front. -/
theorem exists_mem_leftFront_zpow [Finite G] (F : GCA G) (hinj : Function.Injective F)
    {c : ℤ → G} {k : ℤ} (hc : c ∈ LeftFront G k) (n : ℤ) :
    ∃ k' : ℤ, F.zpow hinj n c ∈ LeftFront G k' := by
  have hcne : c ≠ 1 := fun h1 ↦ hc.1 (congrFun h1 k)
  have hne : F.zpow hinj n c ≠ 1 := fun h1 ↦
    hcne (F.zpow_injective hinj n (by rw [h1, map_one]))
  exact exists_mem_leftFront_of_isRightZero ((F.zpow hinj n).isRightZero_map ⟨k, hc.2⟩) hne

/-- First forward record-high step from a lower angular configuration:
if `c ∈ L(k)` is lower angular, the first `m ∈ {1, ..., kF}` with `leftPos (F^m c) > k` yields
another lower angular configuration `F^m c ∈ L(k')` with `k' > k`. -/
theorem lowerAngular_exists_next [Finite G] (F : GCA G) (hinj : Function.Injective F)
    {kF : ℕ}
    (hL : ∀ k : ℤ, ∀ c ∈ LeftFront G k,
      ∃ n : ℤ, |n| ≤ kF ∧ (k : WithBot ℤ) < leftPos (F.zpow hinj n c))
    {c : ℤ → G} {k : ℤ} (hlow : IsLowerAngular F hinj kF c k) :
    ∃ (m : ℕ) (k' : ℤ), 1 ≤ m ∧ m ≤ kF ∧ k < k' ∧
      IsLowerAngular F hinj kF (F.zpow hinj (m : ℤ) c) k' ∧
      ∀ s : ℕ, s < m → leftPos (F.zpow hinj (s : ℤ) c) ≤ (k : WithBot ℤ) := by
  classical
  have hex : ∃ m : ℕ, m ≤ kF ∧ (k : WithBot ℤ) < leftPos (F.zpow hinj (m : ℤ) c) := by
    obtain ⟨n, hn, hpos⟩ := hL k c hlow.1
    have hnpos : 0 < n := by
      by_contra hle
      have hneg : n ≤ 0 := not_lt.mp hle
      have hn_le : (-n).toNat ≤ kF := by
        have := abs_le.mp hn; omega
      have h1 := hlow.2 (-n).toNat hn_le
      have heq : -((-n).toNat : ℤ) = n := by omega
      rw [heq] at h1
      rw [leftPos_gt_iff_of_isRightZero ((F.zpow hinj n).isRightZero_map ⟨k, hlow.1.2⟩)] at hpos
      obtain ⟨j, hkj, hjne⟩ := hpos
      exact hjne (h1 j hkj)
    refine ⟨n.toNat, ?_, ?_⟩
    · have := abs_le.mp hn; omega
    · have heq : (n.toNat : ℤ) = n := by omega
      rwa [heq]
  let m := Nat.find hex
  have hm_spec := Nat.find_spec hex
  have hm_pos : 1 ≤ m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    have hgt : (k : WithBot ℤ) < leftPos (F.zpow hinj (m : ℤ) c) := hm_spec.2
    rw [hm0] at hgt
    simp only [Nat.cast_zero, F.zpow_zero, GCA.id_apply, leftPos_eq_coe_of_mem hlow.1,
      lt_self_iff_false] at hgt
  obtain ⟨k', hk'⟩ := exists_mem_leftFront_zpow F hinj hlow.1 (m : ℤ)
  have hkk' : k < k' := by
    have hgt := hm_spec.2
    rwa [leftPos_eq_coe_of_mem hk', WithBot.coe_lt_coe] at hgt
  have hmin : ∀ s : ℕ, s < m → leftPos (F.zpow hinj (s : ℤ) c) ≤ (k : WithBot ℤ) := fun s hs ↦ by
    by_contra hgt
    exact Nat.find_min hex hs ⟨le_trans (le_of_lt hs) hm_spec.1, not_le.mp hgt⟩
  refine ⟨m, k', hm_pos, hm_spec.1, hkk', ⟨hk', fun i hi j hj ↦ ?_⟩, hmin⟩
  rw [← F.zpow_add]
  by_cases him : i = 0
  · subst him; simp only [Nat.cast_zero, neg_zero, zero_add]; exact hk'.2 j hj
  · by_cases hlt : i < m
    · have hs : m - i < m := by omega
      have hle := hmin (m - i) hs
      rw [leftPos_le_iff_of_isRightZero ((F.zpow hinj _).isRightZero_map ⟨k, hlow.1.2⟩)] at hle
      have heq : -(i : ℤ) + (m : ℤ) = ((m - i : ℕ) : ℤ) := by omega
      rw [heq]
      exact hle j (lt_trans hkk' hj)
    · have hge : m ≤ i := not_lt.mp hlt
      have heq : -(i : ℤ) + (m : ℤ) = -((i - m : ℕ) : ℤ) := by omega
      rw [heq]
      exact hlow.2 (i - m) (by omega) j (lt_trans hkk' hj)

/-- **Lemma 2, part (2)** (`main.tex:786-787`, `l1`):
if `c ∈ L(k)` is a lower angular configuration for an injective expansive GCA `F` (with constant
`kF` from Lemma 1), then for every `i > 0` (in fact every `i ≥ 0`), there exists `j ∈ {1, ..., kF}`
such that `leftPos (F^(i + j) c) > leftPos (F^i c)`. -/
theorem lowerAngular_step [Finite G] (F : GCA G) (hinj : Function.Injective F)
    {kF : ℕ}
    (hL : ∀ k : ℤ, ∀ c ∈ LeftFront G k,
      ∃ n : ℤ, |n| ≤ kF ∧ (k : WithBot ℤ) < leftPos (F.zpow hinj n c))
    {c : ℤ → G} {k : ℤ} (hlow : IsLowerAngular F hinj kF c k) :
    ∀ i : ℕ, ∃ j : ℕ, 1 ≤ j ∧ j ≤ kF ∧
      leftPos (F.zpow hinj (i : ℤ) c) < leftPos (F.zpow hinj ((i + j : ℕ) : ℤ) c) := by
  intro i
  induction i using Nat.strong_induction_on generalizing c k with
  | ind i ih =>
    obtain ⟨m, k', hm1, hmkF, hkk', hlow', hmin⟩ := lowerAngular_exists_next F hinj hL hlow
    by_cases him : i < m
    · refine ⟨m - i, by omega, by omega, ?_⟩
      have harg : ((i + (m - i) : ℕ) : ℤ) = (m : ℤ) := by omega
      rw [harg, leftPos_eq_coe_of_mem hlow'.1]
      exact lt_of_le_of_lt (hmin i him) (WithBot.coe_lt_coe.mpr hkk')
    · have hge : m ≤ i := not_lt.mp him
      have hlt : i - m < i := by omega
      obtain ⟨j, hj1, hjkF, hjgt⟩ := ih (i - m) hlt hlow'
      refine ⟨j, hj1, hjkF, ?_⟩
      rw [← F.zpow_add, ← F.zpow_add] at hjgt
      have h1 : ((i - m : ℕ) : ℤ) + (m : ℤ) = (i : ℤ) := by omega
      have h2 : (((i - m) + j : ℕ) : ℤ) + (m : ℤ) = ((i + j : ℕ) : ℤ) := by omega
      rwa [h1, h2] at hjgt

/-- **Lemma 2, part (1)** (`main.tex:784-785`, `l1`):
if `c ∈ L(k)` is an upper angular configuration for an injective expansive GCA `F` (with constant
`kF` from Lemma 1), then for every `i < 0` (in fact every `i ≤ 0`), there exists `j ∈ {1, ..., kF}`
such that `leftPos (F^(i - j) c) > leftPos (F^i c)`. -/
theorem upperAngular_step [Finite G] (F : GCA G) (hinj : Function.Injective F)
    {kF : ℕ}
    (hL : ∀ k : ℤ, ∀ c ∈ LeftFront G k,
      ∃ n : ℤ, |n| ≤ kF ∧ (k : WithBot ℤ) < leftPos (F.zpow hinj n c))
    {c : ℤ → G} {k : ℤ} (hup : IsUpperAngular F hinj kF c k) :
    ∀ i : ℤ, i < 0 → ∃ j : ℕ, 1 ≤ j ∧ j ≤ kF ∧
      leftPos (F.zpow hinj i c) < leftPos (F.zpow hinj (i - (j : ℤ)) c) := by
  let Finv := F.invOfInjective hinj
  have hFinv_inj := F.invOfInjective_injective hinj
  have hL_inv : ∀ k' : ℤ, ∀ x ∈ LeftFront G k',
      ∃ n : ℤ, |n| ≤ kF ∧ (k' : WithBot ℤ) < leftPos (Finv.zpow hFinv_inj n x) := by
    intro k' x hx
    obtain ⟨n, hn, hpos⟩ := hL k' x hx
    refine ⟨-n, by rwa [abs_neg], ?_⟩
    rwa [zpow_invOfInjective, neg_neg]
  have hlow_inv : IsLowerAngular Finv hFinv_inj kF c k := by
    refine ⟨hup.1, fun t ht j hj ↦ ?_⟩
    rw [zpow_invOfInjective, neg_neg]
    exact hup.2 t ht j hj
  intro i hi
  obtain ⟨j, hj1, hjkF, hgt⟩ := lowerAngular_step Finv hFinv_inj hL_inv hlow_inv (-i).toNat
  refine ⟨j, hj1, hjkF, ?_⟩
  rw [zpow_invOfInjective, zpow_invOfInjective] at hgt
  have h1 : -((-i).toNat : ℤ) = i := by omega
  have h2 : -(((-i).toNat + j : ℕ) : ℤ) = i - (j : ℤ) := by omega
  rwa [h1, h2] at hgt

/-- **Lemma 3** (`main.tex:814-836`, `noangular`):
if `F` is an injective expansive GCA with constant `kF` (Lemma 1) and `F⁻¹` has radius `ρ_inv`,
and `c ∈ L(k)` and `n : ℕ` satisfy `leftPos (F^(-n) c) > k + kF * ρ_inv`, then `F^(-n) c`
cannot be a lower angular configuration. -/
theorem not_isLowerAngular_of_pos_gt [Finite G] (F : GCA G) (hinj : Function.Injective F)
    {kF ρ_inv : ℕ} {Linv : LocalGCA G ρ_inv} (hLinv : Linv.toGCA = F.invOfInjective hinj)
    (hL : ∀ k' : ℤ, ∀ x ∈ LeftFront G k',
      ∃ m : ℤ, |m| ≤ kF ∧ (k' : WithBot ℤ) < leftPos (F.zpow hinj m x))
    {c : ℤ → G} {k k_n : ℤ} (hc : c ∈ LeftFront G k) (n : ℕ)
    (hkn : F.zpow hinj (-(n : ℤ)) c ∈ LeftFront G k_n)
    (hgt : k + (kF : ℤ) * (ρ_inv : ℤ) < k_n) :
    ¬ IsLowerAngular F hinj kF (F.zpow hinj (-(n : ℤ)) c) k_n := by
  intro hlow
  -- Choose `m ∈ {0, ..., n}` maximizing the position of `F^(-m) c`.
  have hfront : ∀ i : ℕ, ∃ ki : ℤ, F.zpow hinj (-(i : ℤ)) c ∈ LeftFront G ki :=
    fun i ↦ exists_mem_leftFront_zpow F hinj hc (-(i : ℤ))
  choose posOf hposOf using hfront
  have hpos_n : posOf n = k_n := leftFront_unique (hposOf n) hkn
  have hpos_0 : posOf 0 = k := by
    have h0 := hposOf 0
    simp only [Nat.cast_zero, neg_zero, F.zpow_zero, GCA.id_apply] at h0
    exact leftFront_unique h0 hc
  have hne_fin : (Finset.range (n + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩
  obtain ⟨m, hm_mem, hm_max⟩ := Finset.exists_max_image (Finset.range (n + 1)) posOf hne_fin
  have hm_le_n : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm_mem)
  have hkn_le_m : k_n ≤ posOf m := by
    rw [← hpos_n]
    exact hm_max n (Finset.mem_range.mpr (Nat.lt_succ_self n))
  -- Step 1: Show `m > kF` from `posOf m ≤ k + m * ρ_inv`.
  have hrad_bound : posOf m ≤ k + (m : ℤ) * (ρ_inv : ℤ) := by
    have hiter : F.zpow hinj (-(m : ℤ)) c = Linv.toGCA^[m] c := by
      rw [hLinv]
      cases m with
      | zero => simp
      | succ m' =>
        change F.zpow hinj (Int.negSucc m') c = _
        rw [zpow_negSucc, pow_apply]
    have hzero := Linv.leftPos_iterate_le_add m hc.2
    rw [← hiter] at hzero
    by_contra hbad
    exact (hposOf m).1 (hzero (posOf m) (not_le.mp hbad))
  have hm_gt_kF : kF < m := by
    have hineq : (kF : ℤ) * (ρ_inv : ℤ) < (m : ℤ) * (ρ_inv : ℤ) := by linarith
    have hρ_pos : (0 : ℤ) < (ρ_inv : ℤ) := by
      by_contra h0
      have hρ0 : (ρ_inv : ℤ) = 0 := by omega
      rw [hρ0, mul_zero, mul_zero] at hineq
      exact lt_irrefl 0 hineq
    have hlt_int : (kF : ℤ) < (m : ℤ) := lt_of_mul_lt_mul_right hineq (le_of_lt hρ_pos)
    exact_mod_cast hlt_int
  -- Step 2: Show `F^(-m) c` violates Lemma 1: for all `|l| ≤ kF`, its front stays `≤ posOf m`.
  obtain ⟨l, hl_abs, hl_gt⟩ := hL (posOf m) (F.zpow hinj (-(m : ℤ)) c) (hposOf m)
  rw [← F.zpow_add] at hl_gt
  rw [leftPos_gt_iff_of_isRightZero ((F.zpow hinj _).isRightZero_map ⟨k, hc.2⟩)] at hl_gt
  obtain ⟨j, hj_gt, hj_ne⟩ := hl_gt
  have hl_bd := abs_le.mp hl_abs
  by_cases hlm : 0 ≤ l
  · -- `0 ≤ l ≤ kF < m`, so `l + (-m) = -(m - l)` with `m - l ∈ {0, ..., n}`.
    let i : ℕ := m - l.toNat
    have hi_le : i ≤ n := by omega
    have hi_eq : l + -(m : ℤ) = -(i : ℤ) := by omega
    rw [hi_eq] at hj_ne
    have hpos_i : posOf i ≤ posOf m := hm_max i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi_le))
    exact hj_ne ((hposOf i).2 j (lt_of_le_of_lt hpos_i hj_gt))
  · -- `l < 0`, so `l + (-m) = -(m + (-l))`.
    let i : ℕ := m + (-l).toNat
    have hi_eq : l + -(m : ℤ) = -(i : ℤ) := by omega
    rw [hi_eq] at hj_ne
    by_cases hi_le : i ≤ n
    · have hpos_i : posOf i ≤ posOf m := hm_max i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi_le))
      exact hj_ne ((hposOf i).2 j (lt_of_le_of_lt hpos_i hj_gt))
    · -- `i > n`: write `i = n + s` with `s = i - n ≤ kF`, using lower angularity of `F^(-n) c`.
      let s : ℕ := i - n
      have hs_le : s ≤ kF := by omega
      have harg : -(i : ℤ) = -(s : ℤ) + -(n : ℤ) := by omega
      rw [harg, F.zpow_add] at hj_ne
      exact hj_ne (hlow.2 s hs_le j (lt_of_le_of_lt hkn_le_m hj_gt))

end GCA

end Papers.arxiv_2510_14568
