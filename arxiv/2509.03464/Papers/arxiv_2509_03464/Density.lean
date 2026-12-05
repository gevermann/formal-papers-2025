module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenzie Fontenot, Iris Nguyen, and Cody
   Olsen, "A Classification of Winning Sets of Cops in \mathbb{Z}^n", arXiv:2509.03464
   (2025-09-03), https://arxiv.org/abs/2509.03464. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_03464.Defs
public import PaperLib.Combinatorics.Grid.BoundaryConnectivity
public import Mathlib.Analysis.SpecificLimits.Basic

import Mathlib.Data.Nat.Log

/-!
# Lattice Cop Density and Half-Space / Line Configurations

This module formalizes basic properties of box density on the $n$-dimensional integer lattice
$\mathbb{Z}^n$ (`Fin n → ℤ`) via centered $\ell_\infty$-boxes
`Combinatorics.Grid.intLInfBall (0 : Fin n → ℤ) m`, along with the concrete density-$1$,
density-$1/2$, and density-$0$ cop configurations studied in the introduction and
coordinate-matching section of the paper.

## Main declarations

- `Papers.arxiv_2509_03464.card_intLInfBall_pos`: strict positivity of
  $|[-m, m]^n \cap \mathbb{Z}^n| = (2m + 1)^n$.
- `Papers.arxiv_2509_03464.densityRatio_nonneg`, `densityRatio_le_one`, `densityRatio_mono`,
  `densityRatio_empty`, `densityRatio_univ`: basic properties of the finite-box density ratio.
- `Papers.arxiv_2509_03464.hasDensity_unique`, `hasDensity_nonneg`, `hasDensity_le_one`,
  `hasDensity_empty`, `hasDensity_univ`, `hasDensity_mono_le`, `hasDensity_zero_of_le`,
  `hasDensity_subset_zero`: basic properties of asymptotic box density.
- `Papers.arxiv_2509_03464.card_filter_upperHalfPlane_intLInfBall`,
  `Papers.arxiv_2509_03464.hasDensity_upperHalfPlane`: upper half-plane in $\mathbb{Z}^2$ has
  density $1/2$.
- `Papers.arxiv_2509_03464.card_filter_evenLines_intLInfBall`,
  `Papers.arxiv_2509_03464.hasDensity_evenLines`: union of even horizontal lines in
  $\mathbb{Z}^2$ has density $1/2$.
- `Papers.arxiv_2509_03464.intAxisPoint_two_pow_mem_expAxisCopSet`,
  `Papers.arxiv_2509_03464.neg_intAxisPoint_two_pow_mem_expAxisCopSet`,
  `Papers.arxiv_2509_03464.hasDensity_expAxisCopSet`: exponential axis cop set
  $\{\pm 2^m e_i \mid m \ge 1\}$ in $\mathbb{Z}^n$ has density $0$.

## Source correspondence

- `main-12.tex`:
  - Definition 1 (`lines 216–220`): `card_intLInfBall_pos`, `densityRatio`, `HasDensity`.
  - Full-lattice density $1$ (`line 220`): `hasDensity_univ`.
  - Upper half-plane density $1/2$ (`lines 220, 296`, Figure 3):
    `upperHalfPlane`, `card_filter_upperHalfPlane_intLInfBall`, `hasDensity_upperHalfPlane`.
  - Even horizontal lines density $1/2$ (`line 296`): `evenLines`,
    `card_filter_evenLines_intLInfBall`, `hasDensity_evenLines`.
  - Exponential axis configuration density $0$ (Theorem 1 construction, `line 369`):
    `expAxisCopSet`, `hasDensity_expAxisCopSet`.
-/

public section

namespace Papers.arxiv_2509_03464

open Combinatorics.Grid

section BoxDensity

/-- The centered $\ell_\infty$ box `Combinatorics.Grid.intLInfBall (0 : Fin n → ℤ) m` is nonempty
and has strictly positive cardinality $(2m + 1)^n$. -/
theorem card_intLInfBall_pos (n m : ℕ) :
    0 < (intLInfBall (0 : Fin n → ℤ) m).card := by
  rw [card_intLInfBall]
  exact Nat.pow_pos (Nat.succ_pos (2 * m))

/-- Every finite-box density ratio `densityRatio A m` is nonnegative. -/
theorem densityRatio_nonneg {n : ℕ} (A : Set (Fin n → ℤ)) (m : ℕ) :
    0 ≤ densityRatio A m := by
  classical
  rw [densityRatio_def]
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Every finite-box density ratio `densityRatio A m` is at most $1$. -/
theorem densityRatio_le_one {n : ℕ} (A : Set (Fin n → ℤ)) (m : ℕ) :
    densityRatio A m ≤ 1 := by
  classical
  rw [densityRatio_def]
  refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
  exact Nat.cast_le.mpr (Finset.card_filter_le _ _)

/-- Monotonicity of `densityRatio` with respect to set inclusion. -/
theorem densityRatio_mono {n : ℕ} {A B : Set (Fin n → ℤ)} (hAB : A ⊆ B) (m : ℕ) :
    densityRatio A m ≤ densityRatio B m := by
  classical
  rw [densityRatio_def, densityRatio_def]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  refine Nat.cast_le.mpr (Finset.card_le_card fun x hx ↦ ?_)
  simp only [Finset.mem_filter] at hx ⊢
  exact ⟨hx.1, hAB hx.2⟩

/-- The finite-box density ratio of the empty set is $0$. -/
@[simp]
lemma densityRatio_empty {n : ℕ} (m : ℕ) :
    densityRatio (∅ : Set (Fin n → ℤ)) m = 0 := by
  classical
  rw [densityRatio_def]
  simp

/-- The finite-box density ratio of the full lattice `Set.univ` is $1$. -/
@[simp]
lemma densityRatio_univ {n : ℕ} (m : ℕ) :
    densityRatio (Set.univ : Set (Fin n → ℤ)) m = 1 := by
  classical
  rw [densityRatio_def]
  have hpos : ((intLInfBall (0 : Fin n → ℤ) m).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (card_intLInfBall_pos n m).ne'
  have hfilt : (intLInfBall (0 : Fin n → ℤ) m).filter (· ∈ (Set.univ : Set (Fin n → ℤ))) =
      intLInfBall (0 : Fin n → ℤ) m := by
    ext x
    simp
  rw [hfilt, div_self hpos]

/-- Asymptotic box density on $\mathbb{Z}^n$ is unique when it exists. -/
theorem hasDensity_unique {n : ℕ} {A : Set (Fin n → ℤ)} {d₁ d₂ : ℝ}
    (h₁ : HasDensity A d₁) (h₂ : HasDensity A d₂) : d₁ = d₂ :=
  tendsto_nhds_unique h₁ h₂

/-- Any asymptotic box density is nonnegative. -/
theorem hasDensity_nonneg {n : ℕ} {A : Set (Fin n → ℤ)} {d : ℝ}
    (h : HasDensity A d) : 0 ≤ d :=
  ge_of_tendsto h (Filter.Eventually.of_forall (densityRatio_nonneg A))

/-- Any asymptotic box density is at most $1$. -/
theorem hasDensity_le_one {n : ℕ} {A : Set (Fin n → ℤ)} {d : ℝ}
    (h : HasDensity A d) : d ≤ 1 :=
  le_of_tendsto h (Filter.Eventually.of_forall (densityRatio_le_one A))

/-- The empty subset of $\mathbb{Z}^n$ has density $0$. -/
theorem hasDensity_empty (n : ℕ) :
    HasDensity (∅ : Set (Fin n → ℤ)) 0 := by
  have h : densityRatio (∅ : Set (Fin n → ℤ)) = fun _ ↦ 0 := funext densityRatio_empty
  rw [hasDensity_iff, h]
  exact tendsto_const_nhds

/-- The full integer lattice $\mathbb{Z}^n$ has density $1$. -/
theorem hasDensity_univ (n : ℕ) :
    HasDensity (Set.univ : Set (Fin n → ℤ)) 1 := by
  have h : densityRatio (Set.univ : Set (Fin n → ℤ)) = fun _ ↦ 1 := funext densityRatio_univ
  rw [hasDensity_iff, h]
  exact tendsto_const_nhds

/-- Monotonicity of asymptotic box density with respect to set inclusion. -/
theorem hasDensity_mono_le {n : ℕ} {A B : Set (Fin n → ℤ)} {d₁ d₂ : ℝ}
    (hAB : A ⊆ B) (hA : HasDensity A d₁) (hB : HasDensity B d₂) : d₁ ≤ d₂ :=
  le_of_tendsto_of_tendsto hA hB (Filter.Eventually.of_forall (densityRatio_mono hAB))

/-- Squeeze criterion for density $0$: if `densityRatio A m` is eventually bounded above by a
sequence converging to $0$, then `A` has density $0$. -/
theorem hasDensity_zero_of_le {n : ℕ} {A : Set (Fin n → ℤ)} {f : ℕ → ℝ}
    (hle : ∀ᶠ m in Filter.atTop, densityRatio A m ≤ f m)
    (hf : Filter.Tendsto f Filter.atTop (nhds 0)) :
    HasDensity A 0 :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hf
    (Filter.Eventually.of_forall (densityRatio_nonneg A)) hle

/-- Every subset of a density-$0$ set in $\mathbb{Z}^n$ also has density $0$. -/
theorem hasDensity_subset_zero {n : ℕ} {A B : Set (Fin n → ℤ)}
    (hAB : A ⊆ B) (hB : HasDensity B 0) : HasDensity A 0 :=
  hasDensity_zero_of_le (Filter.Eventually.of_forall (densityRatio_mono hAB)) hB

end BoxDensity

section DensityHalfPlaneAndLines

private def pairFin2Equiv : (Fin 2 → ℤ) ≃ ℤ × ℤ where
  toFun x := (x 0, x 1)
  invFun p i := if i = 0 then p.1 else p.2
  left_inv x := by
    ext i
    fin_cases i <;> rfl
  right_inv _ := rfl

private lemma card_filter_secondCoord_intLInfBall (P : ℤ → Prop) [DecidablePred P] (m : ℕ) :
    ((intLInfBall (0 : Fin 2 → ℤ) m).filter (fun x ↦ P (x 1))).card =
      (2 * m + 1) * ((Finset.Icc (-(m : ℤ)) (m : ℤ)).filter P).card := by
  let S : Finset (Fin 2 → ℤ) :=
    (intLInfBall (0 : Fin 2 → ℤ) m).filter (fun x ↦ P (x 1))
  let T : Finset (ℤ × ℤ) :=
    Finset.Icc (-(m : ℤ)) (m : ℤ) ×ˢ (Finset.Icc (-(m : ℤ)) (m : ℤ)).filter P
  have himg : S.card = T.card := by
    refine Finset.card_bij (fun x _ ↦ pairFin2Equiv x) ?_ ?_ ?_
    · intro x hx
      simp only [S, Finset.mem_filter, mem_intLInfBall, intLInfDist_le_iff, Pi.zero_apply,
        zero_sub, Int.natAbs_neg] at hx
      simp only [T, pairFin2Equiv, Equiv.coe_fn_mk, Finset.mem_product, Finset.mem_filter,
        Finset.mem_Icc]
      have h0 := hx.1 0
      have h1 := hx.1 1
      refine ⟨by omega, ⟨by omega, hx.2⟩⟩
    · intro x _ y _ hxy
      exact pairFin2Equiv.injective hxy
    · intro p hp
      refine ⟨pairFin2Equiv.symm p, ?_, pairFin2Equiv.apply_symm_apply p⟩
      simp only [T, Finset.mem_product, Finset.mem_filter, Finset.mem_Icc] at hp
      simp only [S, Finset.mem_filter, mem_intLInfBall, intLInfDist_le_iff, Pi.zero_apply,
        zero_sub, Int.natAbs_neg]
      refine ⟨fun i ↦ ?_, ?_⟩
      · fin_cases i
        · simp only [pairFin2Equiv, Equiv.coe_fn_symm_mk]; omega
        · simp only [pairFin2Equiv, Equiv.coe_fn_symm_mk]; omega
      · simpa [pairFin2Equiv] using hp.2.2
  rw [himg, Finset.card_product, Int.card_Icc]
  congr 1
  omega

/-- Exact lattice-point count of `upperHalfPlane` inside $[-m, m]^2$. -/
theorem card_filter_upperHalfPlane_intLInfBall (m : ℕ)
    [DecidablePred (· ∈ upperHalfPlane)] :
    ((intLInfBall (0 : Fin 2 → ℤ) m).filter (· ∈ upperHalfPlane)).card =
      (2 * m + 1) * (m + 1) := by
  have hdec : (intLInfBall (0 : Fin 2 → ℤ) m).filter (· ∈ upperHalfPlane) =
      (intLInfBall (0 : Fin 2 → ℤ) m).filter (fun x ↦ 0 ≤ x 1) := by
    ext x
    simp
  rw [hdec, card_filter_secondCoord_intLInfBall]
  have hfilt : (Finset.Icc (-(m : ℤ)) (m : ℤ)).filter (0 ≤ ·) = Finset.Icc (0 : ℤ) (m : ℤ) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  rw [hfilt, Int.card_Icc, show (m : ℤ) + 1 - 0 = ((m + 1 : ℕ) : ℤ) by omega,
    Int.toNat_natCast]

/-- The upper half-plane in $\mathbb{Z}^2$ has box density $1/2$. -/
theorem hasDensity_upperHalfPlane : HasDensity upperHalfPlane (1 / 2) := by
  classical
  rw [hasDensity_iff]
  have hratio : (fun m : ℕ ↦ densityRatio upperHalfPlane m) =
      fun m : ℕ ↦ ((1 : ℝ) + 1 * (m : ℝ)) / (1 + 2 * (m : ℝ)) := by
    ext m
    rw [densityRatio_def, card_filter_upperHalfPlane_intLInfBall, card_intLInfBall]
    push_cast
    have hpos : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hpos]
    ring
  change Filter.Tendsto (fun m : ℕ ↦ densityRatio upperHalfPlane m) Filter.atTop (nhds (1 / 2))
  rw [hratio]
  exact tendsto_add_mul_div_add_mul_atTop_nhds 1 1 1 (by norm_num)

/-- Exact lattice-point count of `evenLines` inside $[-m, m]^2$. -/
theorem card_filter_evenLines_intLInfBall (m : ℕ)
    [DecidablePred (· ∈ evenLines)] :
    ((intLInfBall (0 : Fin 2 → ℤ) m).filter (· ∈ evenLines)).card =
      (2 * m + 1) * (2 * (m / 2) + 1) := by
  classical
  have hdec : (intLInfBall (0 : Fin 2 → ℤ) m).filter (· ∈ evenLines) =
      (intLInfBall (0 : Fin 2 → ℤ) m).filter (fun x ↦ Even (x 1)) := by
    ext x
    simp
  rw [hdec, card_filter_secondCoord_intLInfBall]
  let q : ℤ := ((m / 2 : ℕ) : ℤ)
  have hfilt : (Finset.Icc (-(m : ℤ)) (m : ℤ)).filter Even =
      (Finset.Icc (-q) q).image (fun k : ℤ ↦ k + k) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Even]
    constructor
    · rintro ⟨hy, k, rfl⟩
      refine ⟨k, ⟨?_, ?_⟩, rfl⟩ <;> (dsimp only [q]; omega)
    · rintro ⟨k, hk, rfl⟩
      refine ⟨⟨?_, ?_⟩, k, rfl⟩ <;> (dsimp only [q] at hk; omega)
  have hinj : Function.Injective (fun k : ℤ ↦ k + k) := fun _ _ h ↦ by
    dsimp only at h
    omega
  rw [hfilt, Finset.card_image_of_injective _ hinj, Int.card_Icc,
    show q + 1 - -q = ((2 * (m / 2) + 1 : ℕ) : ℤ) by dsimp only [q]; omega,
    Int.toNat_natCast]

/-- The union of even horizontal lines in $\mathbb{Z}^2$ has box density $1/2$. -/
theorem hasDensity_evenLines : HasDensity evenLines (1 / 2) := by
  classical
  rw [hasDensity_iff]
  have hlim_lo : Filter.Tendsto (fun m : ℕ ↦ ((0 : ℝ) + 1 * (m : ℝ)) / (1 + 2 * (m : ℝ)))
      Filter.atTop (nhds (1 / 2)) :=
    tendsto_add_mul_div_add_mul_atTop_nhds 0 1 1 (by norm_num)
  have hlim_hi : Filter.Tendsto (fun m : ℕ ↦ ((1 : ℝ) + 1 * (m : ℝ)) / (1 + 2 * (m : ℝ)))
      Filter.atTop (nhds (1 / 2)) :=
    tendsto_add_mul_div_add_mul_atTop_nhds 1 1 1 (by norm_num)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlim_lo hlim_hi ?_ ?_
  · intro m
    rw [densityRatio_def, card_filter_evenLines_intLInfBall, card_intLInfBall]
    have hnat : m ≤ 2 * (m / 2) + 1 := by omega
    have hpos : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
    have hle : (m : ℝ) / (2 * (m : ℝ) + 1) ≤
        ((2 * (m / 2) + 1 : ℕ) : ℝ) / (2 * (m : ℝ) + 1) :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr hnat) hpos.le
    calc
      ((0 : ℝ) + 1 * (m : ℝ)) / (1 + 2 * (m : ℝ))
        = (m : ℝ) / (2 * (m : ℝ) + 1) := by ring
      _ ≤ ((2 * (m / 2) + 1 : ℕ) : ℝ) / (2 * (m : ℝ) + 1) := hle
      _ = (((2 * m + 1) * (2 * (m / 2) + 1) : ℕ) : ℝ) / (((2 * m + 1) ^ 2 : ℕ) : ℝ) := by
          push_cast
          field_simp [hpos.ne']
  · intro m
    rw [densityRatio_def, card_filter_evenLines_intLInfBall, card_intLInfBall]
    have hnat : 2 * (m / 2) + 1 ≤ m + 1 := by omega
    have hpos : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
    have hle : ((2 * (m / 2) + 1 : ℕ) : ℝ) / (2 * (m : ℝ) + 1) ≤
        ((m : ℝ) + 1) / (2 * (m : ℝ) + 1) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hnat) hpos.le
    calc
      (((2 * m + 1) * (2 * (m / 2) + 1) : ℕ) : ℝ) / (((2 * m + 1) ^ 2 : ℕ) : ℝ)
        = ((2 * (m / 2) + 1 : ℕ) : ℝ) / (2 * (m : ℝ) + 1) := by
          push_cast
          field_simp [hpos.ne']
      _ ≤ ((m : ℝ) + 1) / (2 * (m : ℝ) + 1) := hle
      _ = ((1 : ℝ) + 1 * (m : ℝ)) / (1 + 2 * (m : ℝ)) := by ring

end DensityHalfPlaneAndLines

section ExponentialAxisConfiguration

/-- Every positive exponential axis point $2^m e_i$ ($m \ge 1$) belongs to `expAxisCopSet`. -/
lemma intAxisPoint_two_pow_mem_expAxisCopSet {n : ℕ} (i : Fin n) {m : ℕ} (hm : 1 ≤ m) :
    intAxisPoint n i (2 ^ m : ℤ) ∈ expAxisCopSet n :=
  ⟨i, m, hm, Or.inl rfl⟩

/-- Every negative exponential axis point $-2^m e_i$ ($m \ge 1$) belongs to `expAxisCopSet`. -/
lemma neg_intAxisPoint_two_pow_mem_expAxisCopSet {n : ℕ} (i : Fin n) {m : ℕ} (hm : 1 ≤ m) :
    -intAxisPoint n i (2 ^ m : ℤ) ∈ expAxisCopSet n :=
  ⟨i, m, hm, Or.inr rfl⟩

private lemma add_one_sq_le_four_mul_two_pow (k : ℕ) :
    (k + 1) ^ 2 ≤ 4 * 2 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    cases k with
    | zero => decide
    | succ k =>
      cases k with
      | zero => decide
      | succ k =>
        have hk : (k + 4) ^ 2 ≤ 2 * (k + 3) ^ 2 := by
          have hk2 : k ^ 2 ≤ 2 * k ^ 2 := Nat.le_mul_of_pos_left (k ^ 2) (by decide)
          linarith [show (k + 4) ^ 2 = k ^ 2 + 8 * k + 16 by ring,
            show 2 * (k + 3) ^ 2 = 2 * k ^ 2 + 12 * k + 18 by ring]
        calc
          (k + 1 + 1 + 1 + 1) ^ 2 = (k + 4) ^ 2 := by ring
          _ ≤ 2 * (k + 3) ^ 2 := hk
          _ ≤ 2 * (4 * 2 ^ (k + 2)) := Nat.mul_le_mul_left 2 ih
          _ = 4 * 2 ^ (k + 1 + 1 + 1) := by ring

private lemma card_filter_expAxisCopSet_intLInfBall_le (n M : ℕ)
    [DecidablePred (· ∈ expAxisCopSet n)] :
    ((intLInfBall (0 : Fin n → ℤ) M).filter (· ∈ expAxisCopSet n)).card ≤
      2 * n * (Nat.log 2 M + 1) := by
  let f : Fin n × Bool × Fin (Nat.log 2 M + 1) → (Fin n → ℤ) := fun t ↦
    if t.2.1 then intAxisPoint n t.1 (2 ^ t.2.2.1 : ℤ)
    else -intAxisPoint n t.1 (2 ^ t.2.2.1 : ℤ)
  have hsub : (intLInfBall (0 : Fin n → ℤ) M).filter (· ∈ expAxisCopSet n) ⊆
      Finset.univ.image f := by
    intro x hx
    rw [Finset.mem_filter, mem_intLInfBall, intLInfDist_zero_left, mem_expAxisCopSet] at hx
    obtain ⟨hnorm, i, m, _, hxeq⟩ := hx
    have hpow_le : 2 ^ m ≤ M := by
      have hcast : ((2 ^ m : ℤ)).natAbs = 2 ^ m := by
        rw [show (2 ^ m : ℤ) = ((2 ^ m : ℕ) : ℤ) by norm_cast, Int.natAbs_natCast]
      rcases hxeq with rfl | rfl
      · simpa [hcast] using hnorm
      · simpa [hcast] using hnorm
    have hm_lt : m < Nat.log 2 M + 1 :=
      Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by norm_num) hpow_le)
    rw [Finset.mem_image]
    rcases hxeq with rfl | rfl
    · exact ⟨(i, true, ⟨m, hm_lt⟩), Finset.mem_univ _, rfl⟩
    · exact ⟨(i, false, ⟨m, hm_lt⟩), Finset.mem_univ _, rfl⟩
  calc
    ((intLInfBall (0 : Fin n → ℤ) M).filter (· ∈ expAxisCopSet n)).card
      ≤ (Finset.univ.image f).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin n × Bool × Fin (Nat.log 2 M + 1))).card :=
        Finset.card_image_le
    _ = 2 * n * (Nat.log 2 M + 1) := by
        simp [Fintype.card_prod]
        ring

/-- The exponential axis cop configuration $\{\pm 2^m e_i \mid 0 \le i < n,\ 1 \le m\}$ in
$\mathbb{Z}^n$ has box density $0$. -/
theorem hasDensity_expAxisCopSet (n : ℕ) : HasDensity (expAxisCopSet n) 0 := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hempty : expAxisCopSet 0 = ∅ := by
      ext x
      simp only [mem_expAxisCopSet, Set.mem_empty_iff_false, iff_false, not_exists]
      exact fun i ↦ Fin.elim0 i
    rw [hempty]
    exact hasDensity_empty 0
  · rw [hasDensity_iff, Metric.tendsto_atTop]
    intro ε hε
    have hlim : Filter.Tendsto (fun M : ℕ ↦ 4 * (n : ℝ) ^ 2 / (M : ℝ))
        Filter.atTop (nhds 0) :=
      tendsto_const_div_atTop_nhds_zero_nat (4 * (n : ℝ) ^ 2)
    obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp hlim (ε ^ 2) (pow_pos hε 2)
    refine ⟨max M₀ 1, fun M hM ↦ ?_⟩
    have hM1 : 1 ≤ M := (le_max_right M₀ 1).trans hM
    have hMM₀ : M₀ ≤ M := (le_max_left M₀ 1).trans hM
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
    have hbox_le : 2 * M + 1 ≤ (2 * M + 1) ^ n := by
      simpa using Nat.pow_le_pow_right (Nat.succ_pos (2 * M)) hn
    have hratio_le : densityRatio (expAxisCopSet n) M ≤
        ((2 * n * (Nat.log 2 M + 1) : ℕ) : ℝ) / ((2 * M + 1 : ℕ) : ℝ) := by
      rw [densityRatio_def, card_intLInfBall]
      refine div_le_div₀ (Nat.cast_nonneg _) ?_ (by positivity) ?_
      · exact Nat.cast_le.mpr (card_filter_expAxisCopSet_intLInfBall_le n M)
      · exact Nat.cast_le.mpr hbox_le
    have hsq_bound : (densityRatio (expAxisCopSet n) M) ^ 2 ≤
        4 * (n : ℝ) ^ 2 / (M : ℝ) := by
      have hnonneg : 0 ≤ densityRatio (expAxisCopSet n) M :=
        densityRatio_nonneg (expAxisCopSet n) M
      have hlog_sq : ((Nat.log 2 M + 1 : ℕ) : ℝ) ^ 2 ≤ 4 * (M : ℝ) := by
        have hnat : (Nat.log 2 M + 1) ^ 2 ≤ 4 * M :=
          (add_one_sq_le_four_mul_two_pow (Nat.log 2 M)).trans
            (Nat.mul_le_mul_left 4 (Nat.pow_log_le_self 2 (Nat.ne_of_gt hM1)))
        exact_mod_cast hnat
      have hden_sq : 4 * (M : ℝ) ^ 2 ≤ ((2 * M + 1 : ℕ) : ℝ) ^ 2 := by
        have hle : 2 * (M : ℝ) ≤ ((2 * M + 1 : ℕ) : ℝ) := by
          push_cast
          linarith
        calc
          4 * (M : ℝ) ^ 2 = (2 * (M : ℝ)) ^ 2 := by ring
          _ ≤ ((2 * M + 1 : ℕ) : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hle 2
      have hstep1 : (densityRatio (expAxisCopSet n) M) ^ 2 ≤
          (((2 * n * (Nat.log 2 M + 1) : ℕ) : ℝ) / ((2 * M + 1 : ℕ) : ℝ)) ^ 2 :=
        pow_le_pow_left₀ hnonneg hratio_le 2
      have hstep2 :
          (((2 * n * (Nat.log 2 M + 1) : ℕ) : ℝ) / ((2 * M + 1 : ℕ) : ℝ)) ^ 2 =
            4 * (n : ℝ) ^ 2 * ((Nat.log 2 M + 1 : ℕ) : ℝ) ^ 2 /
              ((2 * M + 1 : ℕ) : ℝ) ^ 2 := by
        rw [div_pow]
        congr 1
        push_cast
        ring
      have hstep3 :
          4 * (n : ℝ) ^ 2 * ((Nat.log 2 M + 1 : ℕ) : ℝ) ^ 2 /
              ((2 * M + 1 : ℕ) : ℝ) ^ 2 ≤
            4 * (n : ℝ) ^ 2 * (4 * (M : ℝ)) / (4 * (M : ℝ) ^ 2) := by
        refine div_le_div₀ (by positivity) ?_ (by positivity) hden_sq
        exact mul_le_mul_of_nonneg_left hlog_sq (by positivity)
      have hstep4 :
          4 * (n : ℝ) ^ 2 * (4 * (M : ℝ)) / (4 * (M : ℝ) ^ 2) =
            4 * (n : ℝ) ^ 2 / (M : ℝ) := by
        field_simp [hMpos.ne']
      exact hstep1.trans (hstep2.le.trans (hstep3.trans hstep4.le))
    have hlt_sq : 4 * (n : ℝ) ^ 2 / (M : ℝ) < ε ^ 2 := by
      have hm_dist := hM₀ M hMM₀
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hm_dist
      exact hm_dist
    have hlt_pow : (densityRatio (expAxisCopSet n) M) ^ 2 < ε ^ 2 :=
      hsq_bound.trans_lt hlt_sq
    have hlt : densityRatio (expAxisCopSet n) M < ε :=
      lt_of_pow_lt_pow_left₀ 2 hε.le hlt_pow
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (densityRatio_nonneg (expAxisCopSet n) M)]
    exact hlt

end ExponentialAxisConfiguration

end Papers.arxiv_2509_03464
