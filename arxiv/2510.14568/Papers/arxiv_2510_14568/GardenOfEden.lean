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

public import Papers.arxiv_2510_14568.Defs

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Interval
import Mathlib.Data.Set.Finite.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Separation.Hausdorff

/-!
# Garden of Eden, Reversibility, and Integer Iterates for GCAs

Proves the 1D Garden of Eden theorem (Moore's pre-injectivity implies surjectivity for GCAs,
`main.tex:407, 1109`), constructs the inverse GCA and integer iterates `F^n` (`n : ℤ`) for
every injective GCA on a finite group, proves that every positively expansive GCA is surjective,
and proves the subgroup/quotient injectivity equivalence (`main.tex:999, 1035`).

## Main definitions

- `IsFiniteConfig`: configurations `c : ℤ → G` with finite support `{i | c i ≠ 1}`.
- `GCA.invOfInjective`: the continuous shift-commuting inverse GCA of an injective GCA.
- `GCA.zpow`: integer powers `F^n` (`n : ℤ`) of an injective GCA as a GCA.

## Main results

- `GCA.exists_finiteConfig_ker_of_not_surjective`: 1D Garden of Eden (Moore/Myhill direction).
- `GCA.bijective_of_injective`: every injective GCA on a finite group is bijective (`main.tex:407`).
- `GCA.surjective_of_isPositivelyExpansive`: every positively expansive GCA is surjective.
- `GCA.injective_iff_restrict_and_quotient`: `F` is injective iff both `F̄_H` and `F̃_H` are
  injective (`main.tex:999, 1035`).
-/

public section

namespace Papers.arxiv_2510_14568

open Set

variable {G : Type*} [Group G]

/-- A configuration `c : ℤ → G` is *finite* (`main.tex:500`) if `{i : ℤ | c i ≠ 1}` is finite. -/
def IsFiniteConfig (c : ℤ → G) : Prop :=
  {i : ℤ | c i ≠ 1}.Finite

theorem isFiniteConfig_iff_exists_bound (c : ℤ → G) :
    IsFiniteConfig c ↔ ∃ M : ℕ, ∀ i : ℤ, (M : ℤ) < |i| → c i = 1 := by
  constructor
  · intro hfin
    refine ⟨hfin.toFinset.sup Int.natAbs, fun i hi ↦ ?_⟩
    by_contra hne
    have hmem : i ∈ hfin.toFinset := hfin.mem_toFinset.mpr hne
    have hle : i.natAbs ≤ hfin.toFinset.sup Int.natAbs := Finset.le_sup (f := Int.natAbs) hmem
    have habs : (i.natAbs : ℤ) = |i| := Int.natCast_natAbs i
    omega
  · rintro ⟨M, hM⟩
    refine (Set.finite_Icc (-(M : ℤ)) (M : ℤ)).subset fun i hi ↦ ?_
    simp only [Set.mem_ofPred_eq] at hi
    rw [mem_Icc]
    by_contra hnot
    have hgt : (M : ℤ) < |i| := by
      rw [lt_abs]
      omega
    exact hi (hM i hgt)

theorem IsFiniteConfig.shiftZ {c : ℤ → G} (hc : IsFiniteConfig c) (z : ℤ) :
    IsFiniteConfig (shiftZ z c) := by
  rw [isFiniteConfig_iff_exists_bound] at hc ⊢
  obtain ⟨M, hM⟩ := hc
  refine ⟨M + z.natAbs, fun i hi ↦ ?_⟩
  apply hM
  have hz : (z.natAbs : ℤ) = |z| := Int.natCast_natAbs z
  have htri : |i| ≤ |i + z| + |z| := by
    calc |i| = |(i + z) + (-z)| := by congr 1; omega
      _ ≤ |i + z| + |-z| := abs_add_le _ _
      _ = |i + z| + |z| := by rw [abs_neg]
  push_cast at hi
  omega

/-- Auxiliary exponential inequality for the 1D Garden of Eden pigeonhole argument:
for `q ≥ 2`, `L ≥ 1`, and any `r : ℕ`, there exists `k : ℕ` with `(q^L - 1)^k * q^r < q^(k * L)`. -/
private theorem exists_pow_pred_mul_lt {q L r : ℕ} (hq : 2 ≤ q) :
    ∃ k : ℕ, (q ^ L - 1) ^ k * q ^ r < q ^ (k * L) := by
  have hqL_pos : 0 < q ^ L := Nat.pow_pos (by omega)
  let a : ℝ := ((q ^ L - 1 : ℕ) : ℝ) / (q ^ L : ℝ)
  have ha0 : 0 ≤ a := by positivity
  have ha1 : a < 1 := by
    rw [div_lt_one (by exact_mod_cast hqL_pos)]
    have hlt : q ^ L - 1 < q ^ L := Nat.sub_lt hqL_pos Nat.one_pos
    exact_mod_cast hlt
  have htend := tendsto_pow_atTop_nhds_zero_of_lt_one ha0 ha1
  have hqr_pos : (0 : ℝ) < (q ^ r : ℝ) := by
    have : 0 < q ^ r := Nat.pow_pos (by omega)
    exact_mod_cast this
  have hinv_pos : (0 : ℝ) < ((q ^ r : ℝ))⁻¹ := inv_pos.mpr hqr_pos
  have hev := (Metric.tendsto_atTop.mp htend) _ hinv_pos
  obtain ⟨k, hk⟩ := hev
  refine ⟨k, ?_⟩
  have hdist := hk k le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg ha0 k)] at hdist
  have hreal : (((q ^ L - 1 : ℕ) : ℝ) ^ k) * (q ^ r : ℝ) < ((q ^ L : ℝ) ^ k) := by
    have hdiv : a ^ k = (((q ^ L - 1 : ℕ) : ℝ) ^ k) / ((q ^ L : ℝ) ^ k) := div_pow _ _ k
    rw [hdiv] at hdist
    have hpow_pos : (0 : ℝ) < (q ^ L : ℝ) ^ k := pow_pos (by exact_mod_cast hqL_pos) k
    have h1 : (((q ^ L - 1 : ℕ) : ℝ) ^ k) < ((q ^ r : ℝ))⁻¹ * ((q ^ L : ℝ) ^ k) :=
      (div_lt_iff₀ hpow_pos).mp hdist
    have h2 := mul_lt_mul_of_pos_right h1 hqr_pos
    rwa [mul_assoc, mul_comm ((q ^ L : ℝ) ^ k) (q ^ r : ℝ), ← mul_assoc,
      inv_mul_cancel₀ hqr_pos.ne', one_mul] at h2
  have hpow_eq : ((q ^ L : ℝ) ^ k) = ((q ^ (k * L) : ℕ) : ℝ) := by
    have hnat : (q ^ L) ^ k = q ^ (k * L) := by rw [← pow_mul, mul_comm]
    rw [← hnat]
    push_cast
    rfl
  rw [hpow_eq] at hreal
  exact_mod_cast hreal

namespace GCA

/-- **1D Garden of Eden Theorem (Moore's direction)** (`main.tex:407, 1109`):
if a GCA `F` on a finite group `G` is not surjective, then there exists a nontrivial finite
configuration `c ∈ ker F`. -/
theorem exists_finiteConfig_ker_of_not_surjective [Finite G] (F : GCA G)
    (hnsurj : ¬ Function.Surjective F) :
    ∃ c : ℤ → G, IsFiniteConfig c ∧ c ≠ 1 ∧ F c = 1 := by
  classical
  have : Fintype G := Fintype.ofFinite G
  let : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  have : CompactSpace (ℤ → G) := Pi.compactSpace
  -- Step 1: Since `F` is not surjective and `range F` is closed, extract a forbidden word `w`.
  have hclosed : IsClosed (Set.range (F : (ℤ → G) → (ℤ → G))) := by
    simpa only [image_univ, GCA.coe_toMonoidHom] using
      (isCompact_univ.image F.continuous_toFun).isClosed
  have hne_compl : (Set.range (F : (ℤ → G) → (ℤ → G)))ᶜ.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hemp
    exact hnsurj (Set.range_eq_univ.mp hemp)
  obtain ⟨y, hy⟩ := hne_compl
  have hopen := hclosed.isOpen_compl
  rw [isOpen_pi_iff] at hopen
  obtain ⟨I, s, hs, hsub⟩ := hopen y hy
  let M : ℕ := I.sup Int.natAbs
  let L : ℕ := 2 * M + 1
  have hL : 1 ≤ L := by omega
  let w : Fin L → G := fun j ↦ y ((j : ℤ) - (M : ℤ))
  have hforbid : ∀ c : ℤ → G, ∃ j : Fin L, F c (j : ℤ) ≠ w j := by
    intro c
    by_contra hall
    push Not at hall
    have hmem : F (shiftZ (M : ℤ) c) ∈ Set.pi (↑I) s := by
      intro i hi
      have hiabs : i.natAbs ≤ M := Finset.le_sup (f := Int.natAbs) hi
      have hi1 : (i.natAbs : ℤ) = |i| := Int.natCast_natAbs i
      have hbd : -(M : ℤ) ≤ i ∧ i ≤ (M : ℤ) := abs_le.mp (by omega)
      let j : Fin L := ⟨(i + M).toNat, by omega⟩
      have hj_eq : (j : ℤ) = i + M := by
        change ((i + M).toNat : ℤ) = i + M
        omega
      have hval : F (shiftZ (M : ℤ) c) i = y i := by
        rw [F.map_shiftZ, shiftZ_apply, ← hj_eq, hall j]
        dsimp only [w]
        congr 1
        omega
      rw [hval]
      exact (hs i hi).2
    exact hsub hmem ⟨shiftZ (M : ℤ) c, rfl⟩
  -- Step 2: Obtain radius `ρ` and choose `k` for the pigeonhole bound.
  obtain ⟨ρ, loc, rfl⟩ := F.exists_localGCA
  have hq : 2 ≤ Fintype.card G := by
    by_contra hlt
    have hle1 : Fintype.card G ≤ 1 := by omega
    have : Subsingleton G := Fintype.card_le_one_iff_subsingleton.mp hle1
    exact hnsurj fun z ↦ ⟨1, by ext i; exact Subsingleton.elim _ _⟩
  obtain ⟨k, hk⟩ := exists_pow_pred_mul_lt (L := L) hq (r := 2 * ρ)
  -- Step 3: Embed `Fin (k * L) → G` as finite configurations supported on `[0, k * L - 1]`.
  let embed : (Fin (k * L) → G) → (ℤ → G) := fun u i ↦
    if h : 0 ≤ i ∧ i < ((k * L : ℕ) : ℤ) then u ⟨i.toNat, by omega⟩ else 1
  -- Image cells outside `[-(ρ : ℤ), k * L - 1 + ρ]` are `1`.
  have hout : ∀ (u : Fin (k * L) → G) (i : ℤ),
      i < -(ρ : ℤ) ∨ ((k * L : ℕ) : ℤ) + ρ ≤ i → loc.toGCA (embed u) i = 1 := by
    intro u i hi
    have h1 : loc.toGCA (embed u) i = loc.toGCA 1 i := by
      apply localGCA_eq_of_agree loc
      intro j hj
      rw [abs_le] at hj
      have hnot : ¬ (0 ≤ j ∧ j < ((k * L : ℕ) : ℤ)) := by omega
      simp only [embed, hnot, ↓reduceDIte, Pi.one_apply]
    rw [h1, map_one]
    rfl
  -- Each block `b : Fin k` of length `L` avoids `w`.
  have hblock_ne : ∀ (u : Fin (k * L) → G) (b : Fin k),
      (fun j : Fin L ↦ loc.toGCA (embed u) (((b : ℕ) * L + (j : ℕ) : ℕ) : ℤ)) ≠ w := by
    intro u b heq
    obtain ⟨j, hj⟩ := hforbid (shiftZ (((b : ℕ) * L : ℕ) : ℤ) (embed u))
    rw [loc.toGCA.map_shiftZ, shiftZ_apply] at hj
    have harg : (j : ℤ) + (((b : ℕ) * L : ℕ) : ℤ) = (((b : ℕ) * L + (j : ℕ) : ℕ) : ℤ) := by
      push_cast; omega
    rw [harg] at hj
    exact hj (congrFun heq j)
  -- Define the pigeonhole map into blocks × border cells.
  let Target := (Fin k → { v : Fin L → G // v ≠ w }) × (Fin ρ → G) × (Fin ρ → G)
  let Φ : (Fin (k * L) → G) → Target := fun u ↦
    (fun b ↦ ⟨fun j ↦ loc.toGCA (embed u) (((b : ℕ) * L + (j : ℕ) : ℕ) : ℤ), hblock_ne u b⟩,
     fun r ↦ loc.toGCA (embed u) ((r : ℤ) - (ρ : ℤ)),
     fun r ↦ loc.toGCA (embed u) (((k * L : ℕ) : ℤ) + (r : ℤ)))
  have hcard_lt : Fintype.card Target < Fintype.card (Fin (k * L) → G) := by
    have hsub_card : Fintype.card { v : Fin L → G // v ≠ w } = Fintype.card G ^ L - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fun, Fintype.card_fin]
    simp only [Target, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, hsub_card]
    have hmul_pow : Fintype.card G ^ ρ * Fintype.card G ^ ρ = Fintype.card G ^ (2 * ρ) := by
      rw [← _root_.pow_add, two_mul]
    rw [hmul_pow]
    exact hk
  obtain ⟨u₁, u₂, hne_u, heq_Φ⟩ := Fintype.exists_ne_map_eq_of_card_lt Φ hcard_lt
  -- Step 4: Show `loc.toGCA (embed u₁) = loc.toGCA (embed u₂)` everywhere on `ℤ`.
  have hFeq : loc.toGCA (embed u₁) = loc.toGCA (embed u₂) := by
    ext i
    by_cases hlt_left : i < -(ρ : ℤ)
    · rw [hout u₁ i (Or.inl hlt_left), hout u₂ i (Or.inl hlt_left)]
    · by_cases hge_right : ((k * L : ℕ) : ℤ) + ρ ≤ i
      · rw [hout u₁ i (Or.inr hge_right), hout u₂ i (Or.inr hge_right)]
      · by_cases hneg : i < 0
        · let r : Fin ρ := ⟨(i + ρ).toNat, by omega⟩
          have hr : (r : ℤ) - (ρ : ℤ) = i := by
            change ((i + ρ).toNat : ℤ) - ρ = i
            omega
          have hcomp := congrFun (congrArg (fun x ↦ x.2.1) heq_Φ) r
          simpa [Φ, hr] using hcomp
        · by_cases hmid : i < ((k * L : ℕ) : ℤ)
          · let m : ℕ := i.toNat
            have hm_lt : m < k * L := by omega
            have hLpos : 0 < L := by omega
            let b : Fin k := ⟨m / L, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
            let j : Fin L := ⟨m % L, Nat.mod_lt m hLpos⟩
            have hdecomp : (((b : ℕ) * L + (j : ℕ) : ℕ) : ℤ) = i := by
              have hdiv := Nat.div_add_mod m L
              have hdiv' : m / L * L + m % L = m := by linarith
              change ((m / L * L + m % L : ℕ) : ℤ) = i
              rw [hdiv']
              omega
            have hcomp := congrFun (congrArg Subtype.val
              (congrFun (congrArg Prod.fst heq_Φ) b)) j
            simpa [Φ, hdecomp] using hcomp
          · let r : Fin ρ := ⟨(i - ((k * L : ℕ) : ℤ)).toNat, by omega⟩
            have hr : ((k * L : ℕ) : ℤ) + (r : ℤ) = i := by
              change ((k * L : ℕ) : ℤ) + ((i - ((k * L : ℕ) : ℤ)).toNat : ℤ) = i
              omega
            have hcomp : loc.toGCA (embed u₁) (((k * L : ℕ) : ℤ) + (r : ℤ)) =
                loc.toGCA (embed u₂) (((k * L : ℕ) : ℤ) + (r : ℤ)) :=
              congrFun (congrArg (fun x ↦ x.2.2) heq_Φ) r
            rwa [hr] at hcomp
  -- Step 5: Construct the nontrivial finite kernel element `c = (embed u₂)⁻¹ * embed u₁`.
  refine ⟨(embed u₂)⁻¹ * embed u₁, ?_, ?_, ?_⟩
  · rw [isFiniteConfig_iff_exists_bound]
    refine ⟨k * L, fun i hi ↦ ?_⟩
    have hnot : ¬ (0 ≤ i ∧ i < ((k * L : ℕ) : ℤ)) := by
      rw [lt_abs] at hi
      omega
    simp only [Pi.mul_apply, Pi.inv_apply, embed, hnot, ↓reduceDIte, inv_one, mul_one]
  · intro heq1
    apply hne_u
    ext idx
    have hidx : (embed u₁) (idx : ℤ) = (embed u₂) (idx : ℤ) := by
      have h := congrFun heq1 (idx : ℤ)
      simp only [Pi.mul_apply, Pi.inv_apply, Pi.one_apply] at h
      exact (inv_mul_eq_one.mp h).symm
    have hbd : 0 ≤ (idx : ℤ) ∧ (idx : ℤ) < ((k * L : ℕ) : ℤ) :=
      ⟨by omega, by exact_mod_cast idx.isLt⟩
    have he1 : embed u₁ (idx : ℤ) = u₁ idx := by
      dsimp only [embed]; split_ifs; congr 1
    have he2 : embed u₂ (idx : ℤ) = u₂ idx := by
      dsimp only [embed]; split_ifs; congr 1
    rw [he1, he2] at hidx
    exact hidx
  · rw [map_mul, map_inv, hFeq, inv_mul_cancel]

/-- Every injective GCA on a finite group `G` is surjective (`main.tex:407`). -/
theorem surjective_of_injective [Finite G] (F : GCA G) (hinj : Function.Injective F) :
    Function.Surjective F := by
  by_contra hnsurj
  obtain ⟨c, _, hcne, hFc⟩ := F.exists_finiteConfig_ker_of_not_surjective hnsurj
  exact hcne (hinj (by rw [hFc, map_one]))

/-- Every injective GCA on a finite group `G` is bijective (`main.tex:407`). -/
theorem bijective_of_injective [Finite G] (F : GCA G) (hinj : Function.Injective F) :
    Function.Bijective F :=
  ⟨hinj, F.surjective_of_injective hinj⟩

/-- Every positively expansive GCA on a finite group `G` is surjective (since its kernel is
finite, hence contains no nontrivial finite configuration). -/
theorem surjective_of_isPositivelyExpansive [Finite G] (F : GCA G)
    (hpe : F.IsPositivelyExpansive) : Function.Surjective F := by
  by_contra hnsurj
  obtain ⟨c, hfin, hcne, hFc⟩ := F.exists_finiteConfig_ker_of_not_surjective hnsurj
  obtain ⟨M, hM⟩ := (F.isPositivelyExpansive_iff_exists_window).mp hpe
  obtain ⟨B, hB⟩ := (isFiniteConfig_iff_exists_bound c).mp hfin
  let c' : ℤ → G := shiftZ ((M + B + 1 : ℕ) : ℤ) c
  have hc'ne : c' ≠ 1 := by
    intro h1
    apply hcne
    ext i
    have := congrFun h1 (i - ((M + B + 1 : ℕ) : ℤ))
    simpa [c', shiftZ_apply] using this
  apply hc'ne
  apply hM
  intro n j hj
  cases n with
  | zero =>
    simp only [Function.iterate_zero_apply, c', shiftZ_apply]
    apply hB
    have hjle := abs_le.mp hj
    rw [lt_abs]
    left
    push_cast
    omega
  | succ n =>
    rw [Function.iterate_succ_apply]
    have hFc' : F c' = 1 := by
      dsimp only [c']
      rw [F.map_shiftZ, hFc]
      ext i; rfl
    rw [hFc', ← F.pow_apply, map_one]
    rfl

/-- The inverse of an injective GCA on a finite group `G` is again a GCA (`main.tex:407`). -/
noncomputable def invOfInjective [Finite G] (F : GCA G) (hinj : Function.Injective F) : GCA G := by
  let hbij := F.bijective_of_injective hinj
  let e : (ℤ → G) ≃* (ℤ → G) := MulEquiv.ofBijective F.toMonoidHom hbij
  refine
    { toMonoidHom := e.symm.toMonoidHom
      continuous_toFun := by
        let : TopologicalSpace G := ⊥
        have : DiscreteTopology G := ⟨rfl⟩
        have : CompactSpace (ℤ → G) := Pi.compactSpace
        have : T2Space (ℤ → G) := Pi.t2Space
        have hce : Continuous (e : (ℤ → G) → (ℤ → G)) := F.continuous_toFun
        exact (Continuous.homeoOfEquivCompactToT2 (f := e.toEquiv) hce).continuous_invFun
      comm_shift := fun c ↦ by
        apply hinj
        have hl : F (e.symm (shiftMap c)) = shiftMap c := e.apply_symm_apply (shiftMap c)
        have hr : F (shiftMap (e.symm c)) = shiftMap c := by
          rw [F.map_shift]
          exact congrArg shiftMap (e.apply_symm_apply c)
        exact hl.trans hr.symm }

@[simp]
theorem invOfInjective_apply_self [Finite G] (F : GCA G) (hinj : Function.Injective F)
    (c : ℤ → G) : F.invOfInjective hinj (F c) = c := by
  exact (MulEquiv.ofBijective F.toMonoidHom (F.bijective_of_injective hinj)).symm_apply_apply c

@[simp]
theorem apply_invOfInjective [Finite G] (F : GCA G) (hinj : Function.Injective F)
    (c : ℤ → G) : F (F.invOfInjective hinj c) = c := by
  exact (MulEquiv.ofBijective F.toMonoidHom (F.bijective_of_injective hinj)).apply_symm_apply c

theorem invOfInjective_injective [Finite G] (F : GCA G) (hinj : Function.Injective F) :
    Function.Injective (F.invOfInjective hinj) := by
  intro c₁ c₂ h
  have := congrArg F h
  simpa using this

theorem invOfInjective_comp_self [Finite G] (F : GCA G) (hinj : Function.Injective F) :
    (F.invOfInjective hinj).comp F = GCA.id G := by
  ext c i
  simp [F.invOfInjective_apply_self]

theorem self_comp_invOfInjective [Finite G] (F : GCA G) (hinj : Function.Injective F) :
    F.comp (F.invOfInjective hinj) = GCA.id G := by
  ext c i
  simp [F.apply_invOfInjective]

/-- Integer iterates `F^n` (`n : ℤ`) of an injective GCA on a finite group `G`, as a GCA. -/
noncomputable def zpow [Finite G] (F : GCA G) (hinj : Function.Injective F) : ℤ → GCA G
  | (n : ℕ) => F.pow n
  | Int.negSucc n => (F.invOfInjective hinj).pow (n + 1)

@[simp]
theorem zpow_zero [Finite G] (F : GCA G) (hinj : Function.Injective F) :
    F.zpow hinj 0 = GCA.id G := by
  change F.pow 0 = GCA.id G
  exact F.pow_zero

@[simp]
theorem zpow_natCast [Finite G] (F : GCA G) (hinj : Function.Injective F) (n : ℕ) :
    F.zpow hinj (n : ℤ) = F.pow n := by rfl

@[simp]
theorem zpow_negSucc [Finite G] (F : GCA G) (hinj : Function.Injective F) (n : ℕ) :
    F.zpow hinj (Int.negSucc n) = (F.invOfInjective hinj).pow (n + 1) := by rfl

@[simp]
theorem zpow_one [Finite G] (F : GCA G) (hinj : Function.Injective F) :
    F.zpow hinj 1 = F := by
  ext c i
  change F.pow 1 c i = F c i
  simp

@[simp]
theorem zpow_neg_one [Finite G] (F : GCA G) (hinj : Function.Injective F) :
    F.zpow hinj (-1) = F.invOfInjective hinj := by
  ext c i
  change (F.invOfInjective hinj).pow 1 c i = F.invOfInjective hinj c i
  simp

/-- `F.zpow hinj n` agrees pointwise with `(Equiv.ofBijective F hbij) ^ n`. -/
theorem zpow_apply_eq_equiv [Finite G] (F : GCA G) (hinj : Function.Injective F)
    (hbij : Function.Bijective F) (n : ℤ) (c : ℤ → G) :
    F.zpow hinj n c = (Equiv.ofBijective F hbij ^ n) c := by
  have hinv_eq : ∀ x, F.invOfInjective hinj x = (Equiv.ofBijective F hbij).symm x := fun x ↦ by
    apply hinj
    rw [apply_invOfInjective]
    exact ((Equiv.ofBijective F hbij).apply_symm_apply x).symm
  cases n with
  | ofNat n =>
    change F.pow n c = (Equiv.ofBijective F hbij ^ (n : ℤ)) c
    rw [_root_.zpow_natCast, pow_apply]
    induction n generalizing c with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', _root_.pow_succ', Equiv.Perm.mul_apply, ← ih]
      rfl
  | negSucc n =>
    change (F.invOfInjective hinj).pow (n + 1) c =
      (Equiv.ofBijective F hbij ^ Int.negSucc n) c
    rw [_root_.zpow_negSucc, pow_apply]
    have hpow_inv : (Equiv.ofBijective F hbij ^ (n + 1))⁻¹ =
        (Equiv.ofBijective F hbij)⁻¹ ^ (n + 1) := (inv_pow _ _).symm
    rw [hpow_inv]
    induction (n + 1) generalizing c with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply', _root_.pow_succ', Equiv.Perm.mul_apply, ← ih]
      change F.invOfInjective hinj ((F.invOfInjective hinj)^[m] c) =
        (Equiv.ofBijective F hbij).symm ((F.invOfInjective hinj)^[m] c)
      exact hinv_eq _

theorem zpow_add [Finite G] (F : GCA G) (hinj : Function.Injective F) (m n : ℤ) (c : ℤ → G) :
    F.zpow hinj (m + n) c = F.zpow hinj m (F.zpow hinj n c) := by
  have hbij := F.bijective_of_injective hinj
  rw [zpow_apply_eq_equiv F hinj hbij, zpow_apply_eq_equiv F hinj hbij,
    zpow_apply_eq_equiv F hinj hbij, _root_.zpow_add, Equiv.Perm.mul_apply]

theorem zpow_injective [Finite G] (F : GCA G) (hinj : Function.Injective F) (n : ℤ) :
    Function.Injective (F.zpow hinj n) := by
  have hbij := F.bijective_of_injective hinj
  intro c₁ c₂ h
  rw [zpow_apply_eq_equiv F hinj hbij, zpow_apply_eq_equiv F hinj hbij] at h
  exact (Equiv.ofBijective F hbij ^ n).injective h

theorem zpow_invOfInjective [Finite G] (F : GCA G) (hinj : Function.Injective F) (n : ℤ)
    (c : ℤ → G) :
    (F.invOfInjective hinj).zpow (F.invOfInjective_injective hinj) n c =
      F.zpow hinj (-n) c := by
  have hbij := F.bijective_of_injective hinj
  have hbij' := (F.invOfInjective hinj).bijective_of_injective (F.invOfInjective_injective hinj)
  rw [zpow_apply_eq_equiv _ _ hbij', zpow_apply_eq_equiv _ _ hbij]
  have heq : Equiv.ofBijective (F.invOfInjective hinj) hbij' =
      (Equiv.ofBijective F hbij)⁻¹ := by
    ext x i
    have h : F.invOfInjective hinj x = (Equiv.ofBijective F hbij).symm x := by
      apply hinj
      rw [apply_invOfInjective]
      exact ((Equiv.ofBijective F hbij).apply_symm_apply x).symm
    exact congrFun h i
  rw [heq, inv_zpow, zpow_neg]

/-- `IsExpansive` expressed directly in terms of `F.zpow`. -/
theorem isExpansive_iff_zpow [Finite G] (F : GCA G) (hinj : Function.Injective F) :
    F.IsExpansive ↔
      ∃ ε : ℝ, 0 < ε ∧ ∀ c c' : ℤ → G, c ≠ c' →
        ∃ n : ℤ, tychonoffDist (F.zpow hinj n c) (F.zpow hinj n c') > ε := by
  have hbij := F.bijective_of_injective hinj
  rw [F.isExpansive_iff]
  constructor
  · rintro ⟨hbij', ε, hε, hexp⟩
    refine ⟨ε, hε, fun c c' hne ↦ ?_⟩
    obtain ⟨n, hn⟩ := hexp c c' hne
    refine ⟨n, ?_⟩
    rw [zpow_apply_eq_equiv F hinj hbij' n c, zpow_apply_eq_equiv F hinj hbij' n c']
    exact hn
  · rintro ⟨ε, hε, hexp⟩
    refine ⟨hbij, ε, hε, fun c c' hne ↦ ?_⟩
    obtain ⟨n, hn⟩ := hexp c c' hne
    refine ⟨n, ?_⟩
    rw [← zpow_apply_eq_equiv F hinj hbij n c, ← zpow_apply_eq_equiv F hinj hbij n c']
    exact hn

theorem isExpansive_iff_exists_window_zpow [Finite G] (F : GCA G) (hinj : Function.Injective F) :
    F.IsExpansive ↔
      ∃ M : ℕ, ∀ c : ℤ → G,
        (∀ n : ℤ, ∀ j : ℤ, |j| ≤ M → F.zpow hinj n c j = 1) → c = 1 := by
  have hbij := F.bijective_of_injective hinj
  rw [F.isExpansive_iff_exists_window]
  constructor
  · rintro ⟨hbij', M, hM⟩
    refine ⟨M, fun c hc ↦ hM c fun n j hj ↦ ?_⟩
    rw [← zpow_apply_eq_equiv F hinj hbij']
    exact hc n j hj
  · rintro ⟨M, hM⟩
    refine ⟨hbij, M, fun c hc ↦ hM c fun n j hj ↦ ?_⟩
    rw [zpow_apply_eq_equiv F hinj hbij]
    exact hc n j hj

/-- An injective GCA `F` is expansive iff `F⁻¹` is expansive. -/
theorem isExpansive_invOfInjective_iff [Finite G] (F : GCA G) (hinj : Function.Injective F) :
    (F.invOfInjective hinj).IsExpansive ↔ F.IsExpansive := by
  rw [isExpansive_iff_exists_window_zpow _ (F.invOfInjective_injective hinj),
    isExpansive_iff_exists_window_zpow _ hinj]
  constructor
  · rintro ⟨M, hM⟩
    refine ⟨M, fun c hc ↦ hM c fun n j hj ↦ ?_⟩
    rw [zpow_invOfInjective]
    exact hc (-n) j hj
  · rintro ⟨M, hM⟩
    refine ⟨M, fun c hc ↦ hM c fun n j hj ↦ ?_⟩
    have := hc (-n) j hj
    rwa [zpow_invOfInjective, neg_neg] at this

/-- Subgroup/quotient injectivity equivalence (`main.tex:999, 1035`, citing `[nostro, Theorem 2]`):
for finite `G`, `H ◁ G`, and `F` preserving `H^ℤ`, `F` is injective iff both `F̄_H` and `F̃_H`
are injective. -/
theorem injective_iff_restrict_and_quotient [Finite G] (F : GCA G) (H : Subgroup G) [H.Normal]
    (hinv : F.PreservesSubgroup H) :
    Function.Injective F ↔
      Function.Injective (F.restrict H hinv) ∧ Function.Injective (F.quotient H hinv) := by
  constructor
  · intro hinj
    have hres_inj : Function.Injective (F.restrict H hinv) := by
      intro c₁ c₂ h
      have hG : (fun j ↦ (c₁ j : G)) = (fun j ↦ (c₂ j : G)) := by
        apply hinj
        ext i
        have hi := congrArg Subtype.val (congrFun h i)
        simpa [restrict_apply_coe] using hi
      ext i
      exact congrFun hG i
    have hres_surj : Function.Surjective (F.restrict H hinv) :=
      (F.restrict H hinv).surjective_of_injective hres_inj
    refine ⟨hres_inj, fun q₁ q₂ hq ↦ ?_⟩
    let c₁ : ℤ → G := fun i ↦ Quotient.out (q₁ i)
    let c₂ : ℤ → G := fun i ↦ Quotient.out (q₂ i)
    have hq₁ : q₁ = fun i ↦ QuotientGroup.mk (c₁ i) := by
      ext i; exact (QuotientGroup.out_eq' (q₁ i)).symm
    have hq₂ : q₂ = fun i ↦ QuotientGroup.mk (c₂ i) := by
      ext i; exact (QuotientGroup.out_eq' (q₂ i)).symm
    have hdiff_H : ∀ i, F (c₁⁻¹ * c₂) i ∈ H := by
      intro i
      have hi := congrFun hq i
      rw [hq₁, hq₂, GCA.quotient_mk, GCA.quotient_mk] at hi
      have hmem := QuotientGroup.eq.mp hi
      simpa [map_mul, map_inv, Pi.mul_apply, Pi.inv_apply] using hmem
    let y : ℤ → H := fun i ↦ ⟨F (c₁⁻¹ * c₂) i, hdiff_H i⟩
    obtain ⟨x, hx⟩ := hres_surj y
    have hFeq : F (fun j ↦ (x j : G)) = F (c₁⁻¹ * c₂) := by
      ext i
      have hi := congrArg Subtype.val (congrFun hx i)
      simpa [restrict_apply_coe, y] using hi
    have heq := hinj hFeq
    rw [hq₁, hq₂]
    ext i
    apply QuotientGroup.eq.mpr
    have hci : (c₁ i)⁻¹ * c₂ i = (x i : G) := (congrFun heq i).symm
    rw [hci]
    exact (x i).2
  · rintro ⟨hres, hquot⟩ c₁ c₂ hF
    have hq : F.quotient H hinv (fun j ↦ QuotientGroup.mk (c₁ j)) =
        F.quotient H hinv (fun j ↦ QuotientGroup.mk (c₂ j)) := by
      ext i
      rw [GCA.quotient_mk, GCA.quotient_mk, hF]
    have hqeq := hquot hq
    have hdiff_H : ∀ j, (c₁⁻¹ * c₂) j ∈ H := fun j ↦
      QuotientGroup.eq.mp (congrFun hqeq j)
    let d : ℤ → H := fun j ↦ ⟨(c₁⁻¹ * c₂) j, hdiff_H j⟩
    have hd1 : F.restrict H hinv d = F.restrict H hinv 1 := by
      ext i
      rw [restrict_apply_coe, restrict_apply_coe]
      have h1 : (fun j ↦ ((1 : ℤ → H) j : G)) = (1 : ℤ → G) := rfl
      have hd : (fun j ↦ (d j : G)) = c₁⁻¹ * c₂ := rfl
      rw [h1, hd, map_mul, map_inv, hF, inv_mul_cancel, map_one]
    have hdeq := hres hd1
    ext i
    have hi : (c₁ i)⁻¹ * c₂ i = 1 := congrArg Subtype.val (congrFun hdeq i)
    exact inv_mul_eq_one.mp hi

theorem restrict_zpow_coe [Finite G] (F : GCA G) (hinj : Function.Injective F)
    (H : Subgroup G) [H.Normal] (hinv : F.PreservesSubgroup H)
    (n : ℤ) (c : ℤ → H) (i : ℤ) :
    (((F.restrict H hinv).zpow ((F.injective_iff_restrict_and_quotient H hinv).mp hinj).1 n c i :
      H) : G) = F.zpow hinj n (fun j ↦ (c j : G)) i := by
  have hres_inj := ((F.injective_iff_restrict_and_quotient H hinv).mp hinj).1
  have hinv_coe : ∀ x : ℤ → H,
      (fun j ↦ ((F.restrict H hinv).invOfInjective hres_inj x j : G)) =
        F.invOfInjective hinj (fun j ↦ (x j : G)) := by
    intro x
    apply hinj
    rw [apply_invOfInjective]
    ext j
    have h1 := congrArg Subtype.val
      (congrFun ((F.restrict H hinv).apply_invOfInjective hres_inj x) j)
    rw [restrict_apply_coe] at h1
    exact h1
  cases n with
  | ofNat n =>
    change (((F.restrict H hinv).zpow hres_inj (n : ℤ) c i : H) : G) =
      F.zpow hinj (n : ℤ) (fun j ↦ (c j : G)) i
    rw [zpow_natCast, zpow_natCast, pow_apply, pow_apply]
    exact restrict_iterate_coe F H hinv n c i
  | negSucc n =>
    rw [zpow_negSucc, zpow_negSucc, pow_apply, pow_apply]
    induction (n + 1) generalizing c i with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have h1 := congrFun (hinv_coe (((F.restrict H hinv).invOfInjective hres_inj)^[m] c)) i
      rw [h1]
      have harg : (fun j ↦ ((((F.restrict H hinv).invOfInjective hres_inj)^[m] c j : H) : G)) =
          (F.invOfInjective hinj)^[m] (fun j ↦ (c j : G)) := by
        ext j; exact ih c j
      rw [harg]

theorem quotient_zpow_mk [Finite G] (F : GCA G) (hinj : Function.Injective F)
    (H : Subgroup G) [H.Normal] (hinv : F.PreservesSubgroup H)
    (n : ℤ) (c : ℤ → G) (i : ℤ) :
    let _ : Finite (G ⧸ H) := Finite.of_surjective QuotientGroup.mk QuotientGroup.mk_surjective
    (F.quotient H hinv).zpow ((F.injective_iff_restrict_and_quotient H hinv).mp hinj).2 n
      (fun j ↦ QuotientGroup.mk (c j)) i = QuotientGroup.mk (F.zpow hinj n c i) := by
  intro _
  have hq_inj := ((F.injective_iff_restrict_and_quotient H hinv).mp hinj).2
  have hinv_mk : ∀ x : ℤ → G,
      (F.quotient H hinv).invOfInjective hq_inj (fun j ↦ QuotientGroup.mk (x j)) =
        fun j ↦ QuotientGroup.mk (F.invOfInjective hinj x j) := by
    intro x
    apply hq_inj
    rw [apply_invOfInjective]
    ext j
    rw [GCA.quotient_mk, apply_invOfInjective]
  cases n with
  | ofNat n =>
    change (F.quotient H hinv).zpow hq_inj (n : ℤ) (fun j ↦ QuotientGroup.mk (c j)) i =
      QuotientGroup.mk (F.zpow hinj (n : ℤ) c i)
    rw [zpow_natCast, zpow_natCast, pow_apply, pow_apply]
    exact quotient_iterate_mk F H hinv n c i
  | negSucc n =>
    rw [zpow_negSucc, zpow_negSucc, pow_apply, pow_apply]
    induction (n + 1) generalizing c i with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have hfun : ((F.quotient H hinv).invOfInjective hq_inj)^[m]
          (fun j ↦ QuotientGroup.mk (c j)) =
          fun j ↦ QuotientGroup.mk ((F.invOfInjective hinj)^[m] c j) := by
        ext j; exact ih c j
      rw [hfun, hinv_mk]

end GCA

end Papers.arxiv_2510_14568
