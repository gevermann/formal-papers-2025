module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Petrogradsky, "Dice periodic
   groups", arXiv:2504.00838, https://arxiv.org/abs/2504.00838. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Papers.arxiv_2504_00838.Tetrahedron.Defs

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Tetrahedron Group: Finite 2-Subgroups and Section Structure

Establishes the finite 2-subgroup structure of $G = \langle w, a, b, c \rangle \le \mathrm{Aut}(T)$.

## Main declarations

* `Papers.arxiv_2504_00838.dihedral4Lift`, `existsUnique_dihedral4Hom`: universal property of
  $\mathbf{D}_8 = \langle x, y \mid x^2 = y^2 = (y x)^4 = 1 \rangle$.
* `subgroupAW`, `commute_tetraW_conj_tetraA`, `subgroupAW_mulEquiv`, `subgroupBW_mulEquiv`,
  `subgroupCW_mulEquiv`: $\langle a, w \rangle \cong \mathbf{D}_8$ and symmetric $b, c$ analogues.
* `dihedralFlip`, `subgroupBAction`, `subgroupB`, `subgroupB_mulEquiv`, `subgroupB_card`,
  `subgroupB_finite_isPGroup_two`: $B \cong (\mathbf{D}_8 \times \mathbf{D}_8) \rtimes C_2^2$
  of order $256$.
* `proper_subset_generators_finite_isPGroup_two`: every proper subset of $\{w, a, b, c\}$
  generates a finite 2-group.
* `commute_wConj_of_not_sameTetra`, `wPairSubgroup`, `wPairSubgroup_finite_isPGroup_two`,
  `wPairSubgroup_pow_four`: opposite-tetrahedron conjugates commute, and every
  $\langle w_k, w_s \rangle$ is a finite 2-group of exponent dividing $4$.

## Source correspondence & errata

Formalizes Section 2 (`dice-3.tex`, arXiv:2504.00838,
Lemma 2, Corollary 3, `\eqref{Q8}`), under standard Lean axioms.
Source discrepancies: none.
-/

public section

namespace Papers.arxiv_2504_00838

open TreeAut

/-! ### Universal Properties of `DihedralGroup 4` and `C_2^2` -/

private lemma mul_comm_four {G : Type*} [Group G] {a b c d : G} (h : Commute b c) :
    a * b * (c * d) = a * c * (b * d) := by
  rw [mul_assoc, ← mul_assoc b, h.eq, mul_assoc, ← mul_assoc]
private lemma inv_of_sq_eq_one {G : Type*} [Group G] {x : G} (hx : x ^ 2 = 1) : x⁻¹ = x :=
  inv_eq_of_mul_eq_one_right (by rw [← sq]; exact hx)
private lemma pow_zmod_add {n : ℕ} [NeZero n] {G : Type*} [Group G] {u : G}
    (hu : u ^ n = 1) (i j : ZMod n) : u ^ (i + j).val = u ^ i.val * u ^ j.val := by
  rw [ZMod.val_add, ← pow_add]
  conv_rhs => rw [← Nat.div_add_mod (i.val + j.val) n, pow_add, pow_mul, hu, one_pow, one_mul]
private lemma pow_zmod_sub {n : ℕ} [NeZero n] {G : Type*} [Group G] {u : G}
    (hu : u ^ n = 1) (i j : ZMod n) : u ^ (j - i).val = (u ^ i.val)⁻¹ * u ^ j.val :=
  eq_inv_mul_iff_mul_eq.mpr (by rw [← pow_zmod_add hu, add_sub_cancel])
private lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> [exact Or.inl rfl; exact Or.inr rfl]
private lemma zmod4_cases (x : ZMod 4) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by
  fin_cases x <;> [exact Or.inl rfl; exact Or.inr (Or.inl rfl);
    exact Or.inr (Or.inr (Or.inl rfl)); exact Or.inr (Or.inr (Or.inr rfl))]

private def twoGenC2Hom {G : Type*} [Group G] (u v : G)
    (hu : u ^ 2 = 1) (hv : v ^ 2 = 1) (huv : Commute u v) :
    Multiplicative (Fin 2 → ZMod 2) →* G where
  toFun g := u ^ (Multiplicative.toAdd g 0).val * v ^ (Multiplicative.toAdd g 1).val
  map_one' := by simp
  map_mul' g₁ g₂ := by
    simp only [toAdd_mul, Pi.add_apply, pow_zmod_add hu, pow_zmod_add hv]
    exact mul_comm_four ((huv.pow_left _).pow_right _)

private lemma twoGenC2Hom_gen0 {G : Type*} [Group G] (u v : G) (hu : u ^ 2 = 1) (hv : v ^ 2 = 1)
    (huv : Commute u v) : twoGenC2Hom u v hu hv huv (Multiplicative.ofAdd ![1, 0]) = u := by
  change u ^ (1 : ZMod 2).val * v ^ (0 : ZMod 2).val = u
  rw [show (1 : ZMod 2).val = 1 from rfl, show (0 : ZMod 2).val = 0 from rfl]; simp
private lemma twoGenC2Hom_gen1 {G : Type*} [Group G] (u v : G) (hu : u ^ 2 = 1) (hv : v ^ 2 = 1)
    (huv : Commute u v) : twoGenC2Hom u v hu hv huv (Multiplicative.ofAdd ![0, 1]) = v := by
  change u ^ (0 : ZMod 2).val * v ^ (1 : ZMod 2).val = v
  rw [show (1 : ZMod 2).val = 1 from rfl, show (0 : ZMod 2).val = 0 from rfl]; simp
private lemma twoGenC2Hom_gen01 {G : Type*} [Group G] (u v : G) (hu : u ^ 2 = 1) (hv : v ^ 2 = 1)
    (huv : Commute u v) : twoGenC2Hom u v hu hv huv (Multiplicative.ofAdd ![1, 1]) = u * v := by
  change u ^ (1 : ZMod 2).val * v ^ (1 : ZMod 2).val = u * v
  rw [show (1 : ZMod 2).val = 1 from rfl]; simp

private lemma dihedral_conj_pow {G : Type*} [Group G] {x y : G}
    (hx : x ^ 2 = 1) (hy : y ^ 2 = 1) (k : ℕ) : x * (x * y) ^ k * x = ((x * y) ^ k)⁻¹ := by
  have hxinv := inv_of_sq_eq_one hx; have hyinv := inv_of_sq_eq_one hy
  have h1 : x * (x * y) * x⁻¹ = (x * y)⁻¹ := by
    rw [hxinv, mul_inv_rev, hxinv, hyinv, ← mul_assoc, ← sq, hx, one_mul]
  rw [show x * (x * y) ^ k * x = x * (x * y) ^ k * x⁻¹ by rw [hxinv], ← conj_pow, h1, inv_pow]
private lemma xy_pow_four {G : Type*} [Group G] {x y : G}
    (hx : x ^ 2 = 1) (hy : y ^ 2 = 1) (hxy : (y * x) ^ 4 = 1) : (x * y) ^ 4 = 1 :=
  inv_eq_one.mp (by rw [← inv_pow, mul_inv_rev, inv_of_sq_eq_one hx, inv_of_sq_eq_one hy, hxy])

/-- Universal homomorphism out of `DihedralGroup 4` sending `sr 0 ↦ x` and `sr 1 ↦ y` for
involutions `x, y : G` satisfying `(y * x) ^ 4 = 1`. -/
def dihedral4Lift {G : Type*} [Group G] (x y : G)
    (hx : x ^ 2 = 1) (hy : y ^ 2 = 1) (hxy : (y * x) ^ 4 = 1) : DihedralGroup 4 →* G where
  toFun | .r i => (x * y) ^ i.val | .sr i => x * (x * y) ^ i.val
  map_one' := by change (x * y) ^ (0 : ZMod 4).val = 1; simp
  map_mul' a b := by
    have hu : (x * y) ^ 4 = 1 := xy_pow_four hx hy hxy
    have hcomm : ∀ k : ℕ, x * ((x * y) ^ k)⁻¹ = (x * y) ^ k * x := fun k ↦ by
      rw [← dihedral_conj_pow hx hy k, ← mul_assoc, ← mul_assoc, ← sq, hx, one_mul]
    cases a with
    | r i => cases b with
      | r j => exact pow_zmod_add hu i j
      | sr j =>
        change x * (x * y) ^ (j - i).val = (x * y) ^ i.val * (x * (x * y) ^ j.val)
        rw [pow_zmod_sub hu, ← mul_assoc, hcomm, mul_assoc]
    | sr i => cases b with
      | r j =>
        change x * (x * y) ^ (i + j).val = x * (x * y) ^ i.val * (x * y) ^ j.val
        rw [pow_zmod_add hu, mul_assoc]
      | sr j =>
        change (x * y) ^ (j - i).val = x * (x * y) ^ i.val * (x * (x * y) ^ j.val)
        rw [pow_zmod_sub hu, ← mul_assoc, dihedral_conj_pow hx hy]

@[simp] theorem dihedral4Lift_sr_zero {G : Type*} [Group G] (x y : G) (hx : x ^ 2 = 1)
    (hy : y ^ 2 = 1) (hxy : (y * x) ^ 4 = 1) : dihedral4Lift x y hx hy hxy (.sr 0) = x := by
  change x * (x * y) ^ (0 : ZMod 4).val = x; simp
@[simp] theorem dihedral4Lift_sr_one {G : Type*} [Group G] (x y : G) (hx : x ^ 2 = 1)
    (hy : y ^ 2 = 1) (hxy : (y * x) ^ 4 = 1) : dihedral4Lift x y hx hy hxy (.sr 1) = y := by
  change x * (x * y) ^ (1 : ZMod 4).val = y
  rw [show (1 : ZMod 4).val = 1 from rfl, pow_one, ← mul_assoc, ← sq, hx, one_mul]
theorem dihedral4Lift_r_one {G : Type*} [Group G] (x y : G) (hx : x ^ 2 = 1) (hy : y ^ 2 = 1)
    (hxy : (y * x) ^ 4 = 1) : dihedral4Lift x y hx hy hxy (.r 1) = x * y := by
  rw [show (DihedralGroup.r 1 : DihedralGroup 4) = .sr 0 * .sr 1 by decide,
    map_mul, dihedral4Lift_sr_zero, dihedral4Lift_sr_one]
theorem dihedral4Lift_r_three {G : Type*} [Group G] (x y : G) (hx : x ^ 2 = 1) (hy : y ^ 2 = 1)
    (hxy : (y * x) ^ 4 = 1) : dihedral4Lift x y hx hy hxy (.r 3) = y * x := by
  rw [show (DihedralGroup.r 3 : DihedralGroup 4) = .sr 1 * .sr 0 by decide,
    map_mul, dihedral4Lift_sr_one, dihedral4Lift_sr_zero]

private lemma dihedral4_r_eq (i : ZMod 4) :
    (DihedralGroup.r i : DihedralGroup 4) = (.r 1) ^ i.val := by
  rw [DihedralGroup.r_one_pow, ZMod.natCast_zmod_val]
private lemma dihedral4_sr_eq (i : ZMod 4) :
    (DihedralGroup.sr i : DihedralGroup 4) = .sr 0 * (.r 1) ^ i.val := by
  rw [DihedralGroup.r_one_pow, ZMod.natCast_zmod_val, DihedralGroup.sr_mul_r, zero_add]

private lemma dihedral4_hom_ext {G : Type*} [Group G] {f g : DihedralGroup 4 →* G}
    (h0 : f (.sr 0) = g (.sr 0)) (h1 : f (.sr 1) = g (.sr 1)) : f = g := by
  have hr1 : f (.r 1) = g (.r 1) := by
    rw [show (DihedralGroup.r 1 : DihedralGroup 4) = .sr 0 * .sr 1 by decide,
      map_mul, map_mul, h0, h1]
  ext d; cases d with
  | r i => rw [dihedral4_r_eq, map_pow, map_pow, hr1]
  | sr i => rw [dihedral4_sr_eq, map_mul, map_mul, map_pow, map_pow, h0, hr1]

private lemma dihedral4_commute_of_gens {G : Type*} [Group G] (f : DihedralGroup 4 →* G)
    {z : G} (h0 : Commute (f (.sr 0)) z) (h1 : Commute (f (.sr 1)) z) (d : DihedralGroup 4) :
    Commute (f d) z := by
  have hr1 : Commute (f (.r 1)) z := by
    rw [show (DihedralGroup.r 1 : DihedralGroup 4) = .sr 0 * .sr 1 by decide, map_mul]
    exact h0.mul_left h1
  cases d with
  | r i => rw [dihedral4_r_eq, map_pow]; exact hr1.pow_left i.val
  | sr i => rw [dihedral4_sr_eq, map_mul, map_pow]; exact h0.mul_left (hr1.pow_left i.val)

theorem dihedral4Lift_unique {G : Type*} [Group G] {x y : G} {hx : x ^ 2 = 1} {hy : y ^ 2 = 1}
    {hxy : (y * x) ^ 4 = 1} (f : DihedralGroup 4 →* G) (h0 : f (.sr 0) = x) (h1 : f (.sr 1) = y) :
    f = dihedral4Lift x y hx hy hxy :=
  dihedral4_hom_ext (h0.trans (dihedral4Lift_sr_zero x y hx hy hxy).symm)
    (h1.trans (dihedral4Lift_sr_one x y hx hy hxy).symm)

/-- Existence and uniqueness of a homomorphism out of `DihedralGroup 4` matching the
presentation `⟨x, y | x² = y² = (y * x)⁴ = 1⟩`. -/
theorem existsUnique_dihedral4Hom {G : Type*} [Group G] (x y : G) (hx : x ^ 2 = 1) (hy : y ^ 2 = 1)
    (hxy : (y * x) ^ 4 = 1) : ∃! f : DihedralGroup 4 →* G, f (.sr 0) = x ∧ f (.sr 1) = y :=
  ⟨dihedral4Lift x y hx hy hxy,
    ⟨dihedral4Lift_sr_zero x y hx hy hxy, dihedral4Lift_sr_one x y hx hy hxy⟩,
    fun f ⟨h0, h1⟩ ↦ dihedral4Lift_unique f h0 h1⟩

private lemma dihedral4_pow_four (d : DihedralGroup 4) : d ^ 4 = 1 := by
  cases d with
  | r i => rw [DihedralGroup.r_pow, show ((4 : ℕ) : ZMod 4) = 0 from rfl, mul_zero]; rfl
  | sr i =>
    have h4 : (DihedralGroup.sr i : DihedralGroup 4) ^ 4 = (DihedralGroup.sr i ^ 2) ^ 2 := by
      rw [← pow_mul]
    rw [h4, sq (DihedralGroup.sr i), DihedralGroup.sr_mul_self, one_pow]
private lemma isPGroup_two_dihedral4 : IsPGroup 2 (DihedralGroup 4) :=
  IsPGroup.of_card (n := 3) (by rw [DihedralGroup.nat_card]; rfl)

/-! ### Lemma 4: Conjugates from Opposite Tetrahedrons Commute -/

/-- If `k, s ∈ Fin 8` belong to different tetrahedrons, then `w_k` and `w_s` commute. -/
theorem commute_wConj_of_not_sameTetra {k s : Fin 8} (h : ¬ sameTetra k s) :
    Commute (wConj k) (wConj s) := by
  apply treeAut_ext_level1
  · simp [firstLevelPerm_mul]
  · intro x
    rw [restrictLetter_mul, restrictLetter_mul, firstLevelPerm_wConj, firstLevelPerm_wConj,
      Equiv.Perm.one_apply]
    by_cases hkx : sameTetra k x
    · have hsx : ¬ sameTetra s x := fun hsx ↦ by
        rw [sameTetra_iff] at h hkx hsx; exact h (hkx.trans hsx.symm)
      rw [restrictLetter_wConj_eq_one_of_not_sameTetra hsx, mul_one, one_mul]
    · rw [restrictLetter_wConj_eq_one_of_not_sameTetra hkx, one_mul, mul_one]

/-! ### Lemma 1: Dihedral Subgroups `⟨a, w⟩`, `⟨b, w⟩`, `⟨c, w⟩` -/

private def restrictLetterHom {H : Type*} [Group H] (f : H →* TreeAut (Fin 8))
    (hf : ∀ a, (f a).firstLevelPerm = 1) (x : Fin 8) : H →* TreeAut (Fin 8) where
  toFun a := (f a).restrictLetter x
  map_one' := by simp
  map_mul' a b := by rw [map_mul, restrictLetter_mul, hf b, Equiv.Perm.one_apply]

private lemma restrictLetter_pow_of_firstLevelPerm_one {g : TreeAut (Fin 8)}
    (hg : g.firstLevelPerm = 1) (n : ℕ) (x : Fin 8) :
    (g ^ n).restrictLetter x = (g.restrictLetter x) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, restrictLetter_mul, hg, Equiv.Perm.one_apply, ih, pow_succ]

private lemma tetraW_mul_hElem_pow_four {k : Fin 8} (hk : k ∈ blackTetra) :
    (tetraW * hElem k) ^ 4 = 1 := by
  have hk0 : ¬ sameTetra 0 k := fun h ↦
    (not_mem_redTetra_iff_mem_blackTetra k).mpr hk
      ((sameTetra_iff 0 k).mp h |>.mp (by simp [mem_redTetra_iff]))
  have hcomm : Commute tetraW (wConj k) := by
    simpa [wConj_zero] using commute_wConj_of_not_sameTetra hk0
  have hsq : (tetraW * hElem k) ^ 2 = tetraW * wConj k := by
    rw [sq, wConj_def, hElem_inv]; simp only [mul_assoc]
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hsq, hcomm.mul_pow, tetraW_sq, wConj_sq, one_mul]

private lemma hElem_mul_tetraW_pow_four {k : Fin 8} (hk : k ∈ blackTetra) :
    (hElem k * tetraW) ^ 4 = 1 :=
  xy_pow_four (hElem_sq k) tetraW_sq (tetraW_mul_hElem_pow_four hk)

private def dihedral4ToHW {k : Fin 8} (hk : k ∈ blackTetra) :
    DihedralGroup 4 →* Subgroup.closure ({hElem k, tetraW} : Set (TreeAut (Fin 8))) :=
  dihedral4Lift
    ⟨hElem k, Subgroup.subset_closure (by simp)⟩ ⟨tetraW, Subgroup.subset_closure (by simp)⟩
    (Subtype.ext (hElem_sq k)) (Subtype.ext tetraW_sq)
    (Subtype.ext (tetraW_mul_hElem_pow_four hk))

private lemma dihedral4Lift_surjective_closure {x y : TreeAut (Fin 8)} (hx : x ^ 2 = 1)
    (hy : y ^ 2 = 1) (hxy : (y * x) ^ 4 = 1) :
    Function.Surjective (dihedral4Lift
      (⟨x, Subgroup.subset_closure (by simp)⟩ : Subgroup.closure ({x, y} : Set (TreeAut (Fin 8))))
      ⟨y, Subgroup.subset_closure (by simp)⟩
      (Subtype.ext hx) (Subtype.ext hy) (Subtype.ext hxy)) := by
  set f := dihedral4Lift
    (⟨x, Subgroup.subset_closure (by simp)⟩ : Subgroup.closure ({x, y} : Set (TreeAut (Fin 8))))
    ⟨y, Subgroup.subset_closure (by simp)⟩ (Subtype.ext hx) (Subtype.ext hy) (Subtype.ext hxy)
  intro ⟨_, hg⟩
  refine Subgroup.closure_induction (p := fun z hz ↦ ∃ d, f d = ⟨z, hz⟩) (fun _ hz ↦ ?_)
    ⟨1, map_one _⟩ (fun _ _ _ _ ⟨d₁, h₁⟩ ⟨d₂, h₂⟩ ↦ ⟨d₁ * d₂, by rw [map_mul, h₁, h₂]; rfl⟩)
    (fun _ _ ⟨d, hd⟩ ↦ ⟨d⁻¹, by rw [map_inv, hd]; rfl⟩) hg
  rcases hz with rfl | rfl
  · exact ⟨.sr 0, dihedral4Lift_sr_zero _ _ _ _ _⟩
  · exact ⟨.sr 1, dihedral4Lift_sr_one _ _ _ _ _⟩

private lemma dihedral4ToHW_injective {k : Fin 8} (hk : k ∈ blackTetra) :
    Function.Injective (dihedral4ToHW hk) := by
  have hk_not_red : k ∉ redTetra := (not_mem_redTetra_iff_mem_blackTetra k).mpr hk
  have hperm_sq : (hElem k).firstLevelPerm ^ 2 = 1 := by
    rw [← firstLevelPerm_pow, hElem_sq, firstLevelPerm_one]
  have hperm_ne : (hElem k).firstLevelPerm ≠ 1 := fun h ↦
    hk_not_red ((by simpa using DFunLike.congr_fun h 0 : k = 0) ▸ (by simp [mem_redTetra_iff]))
  have hodd : ∀ m, Odd m → (hElem k).firstLevelPerm ^ m ≠ 1 := fun m ⟨t, ht⟩ h ↦
    hperm_ne (by simpa [ht, pow_add, pow_mul, hperm_sq] using h)
  have hfl_r : ∀ i : ZMod 4, (dihedral4ToHW hk (.r i) : TreeAut (Fin 8)).firstLevelPerm =
      (hElem k).firstLevelPerm ^ i.val := fun i ↦ by
    simp [dihedral4ToHW, dihedral4Lift, firstLevelPerm_pow, firstLevelPerm_mul]
  have hfl_sr : ∀ i : ZMod 4, (dihedral4ToHW hk (.sr i) : TreeAut (Fin 8)).firstLevelPerm =
      (hElem k).firstLevelPerm ^ (i.val + 1) := fun i ↦ by
    simp [dihedral4ToHW, dihedral4Lift, firstLevelPerm_pow, firstLevelPerm_mul, pow_succ']
  rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
  intro d hd
  have h1 : (dihedral4ToHW hk d : TreeAut (Fin 8)) = 1 := congrArg Subtype.val hd
  have hfl1 : (dihedral4ToHW hk d : TreeAut (Fin 8)).firstLevelPerm = 1 := by rw [h1]; simp
  cases d with
  | r i =>
    rcases zmod4_cases i with rfl | rfl | rfl | rfl
    · rfl
    · exact absurd (hfl_r 1 ▸ hfl1) (hodd _ ⟨0, rfl⟩)
    · exfalso; apply tetraW_ne_one
      have h2 : wConj k * tetraW = 1 := by
        have hval : (hElem k * tetraW) ^ 2 = 1 := h1
        rwa [sq, show hElem k * tetraW * (hElem k * tetraW) = wConj k * tetraW from by
          rw [wConj_def, hElem_inv]; simp only [mul_assoc]] at hval
      simpa [restrictLetter_mul, restrictLetter_tetraW_eq_one_of_not_mem_redTetra hk_not_red] using
        congrArg (fun g : TreeAut (Fin 8) ↦ g.restrictLetter 0) h2
    · exact absurd (hfl_r 3 ▸ hfl1) (hodd _ ⟨1, rfl⟩)
  | sr i =>
    rcases zmod4_cases i with rfl | rfl | rfl | rfl
    · exact absurd (hfl_sr 0 ▸ hfl1) (hodd _ ⟨0, rfl⟩)
    · exact absurd ((congrArg Subtype.val (dihedral4Lift_sr_one _ _ _ _ _)).symm.trans h1)
        tetraW_ne_one
    · exact absurd (hfl_sr 2 ▸ hfl1) (hodd _ ⟨1, rfl⟩)
    · exfalso; apply wConj_ne_one k
      have hpow : (hElem k * tetraW) ^ 3 = tetraW * hElem k := by
        simpa [mul_inv_rev, hElem_inv, tetraW_inv] using eq_inv_of_mul_eq_one_right
          (by rw [← pow_succ', hElem_mul_tetraW_pow_four hk] :
            (hElem k * tetraW) * (hElem k * tetraW) ^ 3 = 1)
      exact (show (dihedral4ToHW hk (.sr 3) : TreeAut (Fin 8)) = wConj k from by
        change hElem k * (hElem k * tetraW) ^ 3 = wConj k
        rw [hpow, wConj_def, hElem_inv, mul_assoc]).symm.trans h1

private noncomputable def subgroupHW_mulEquiv {k : Fin 8} (hk : k ∈ blackTetra) :
    Subgroup.closure ({hElem k, tetraW} : Set (TreeAut (Fin 8))) ≃* DihedralGroup 4 :=
  (MulEquiv.ofBijective (dihedral4ToHW hk)
    ⟨dihedral4ToHW_injective hk,
     dihedral4Lift_surjective_closure (hElem_sq k) tetraW_sq (tetraW_mul_hElem_pow_four hk)⟩).symm

/-- The two-generator subgroup `A = ⟨a, w⟩ ≤ TreeAut (Fin 8)`. -/
def subgroupAW : Subgroup (TreeAut (Fin 8)) := Subgroup.closure {tetraA, tetraW}

theorem subgroupAW_def : subgroupAW = Subgroup.closure {tetraA, tetraW} := by rfl
theorem tetraA_mem_subgroupAW : tetraA ∈ subgroupAW := Subgroup.subset_closure (by simp)
theorem tetraW_mem_subgroupAW : tetraW ∈ subgroupAW := Subgroup.subset_closure (by simp)

/-- The directed generator `w` and its conjugate `a⁻¹ w a` commute. -/
theorem commute_tetraW_conj_tetraA : Commute tetraW (tetraA⁻¹ * tetraW * tetraA) := by
  simpa [wConj_def] using commute_wConj_of_not_sameTetra
    (show ¬ sameTetra 0 1 by simp [sameTetra_iff, mem_redTetra_iff])

/-- Explicit group isomorphism `A = ⟨a, w⟩ ≃* DihedralGroup 4` sending `a ↦ sr 0` and
`w ↦ sr 1`. -/
noncomputable def subgroupAW_mulEquiv : subgroupAW ≃* DihedralGroup 4 :=
  (MulEquiv.subgroupCongr (by rw [subgroupAW_def, ← hElem_one])).trans
    (subgroupHW_mulEquiv (k := 1) (by simp [mem_blackTetra_iff]))

@[simp] theorem subgroupAW_mulEquiv_symm_sr_zero :
    (subgroupAW_mulEquiv.symm (.sr 0) : TreeAut (Fin 8)) = tetraA := by
  change (dihedral4ToHW (k := 1) (by simp [mem_blackTetra_iff]) (.sr 0) : TreeAut (Fin 8)) = _
  rw [dihedral4ToHW, dihedral4Lift_sr_zero]; exact hElem_one

@[simp] theorem subgroupAW_mulEquiv_symm_sr_one :
    (subgroupAW_mulEquiv.symm (.sr 1) : TreeAut (Fin 8)) = tetraW := by
  change (dihedral4ToHW (k := 1) (by simp [mem_blackTetra_iff]) (.sr 1) : TreeAut (Fin 8)) = _
  rw [dihedral4ToHW, dihedral4Lift_sr_one]

@[simp] theorem subgroupAW_mulEquiv_tetraA :
    subgroupAW_mulEquiv ⟨tetraA, tetraA_mem_subgroupAW⟩ = .sr 0 :=
  subgroupAW_mulEquiv.symm.injective (Subtype.ext (by simp))

@[simp] theorem subgroupAW_mulEquiv_tetraW :
    subgroupAW_mulEquiv ⟨tetraW, tetraW_mem_subgroupAW⟩ = .sr 1 :=
  subgroupAW_mulEquiv.symm.injective (Subtype.ext (by simp))

/-- The dihedral subgroup `subgroupAW = ⟨a, w⟩` has order `8`. -/
theorem subgroupAW_card : Nat.card subgroupAW = 8 := by
  rw [Nat.card_congr subgroupAW_mulEquiv.toEquiv, DihedralGroup.nat_card]

/-- Explicit group isomorphism `⟨b, w⟩ ≃* DihedralGroup 4` sending `b ↦ sr 0` and `w ↦ sr 1`. -/
noncomputable def subgroupBW_mulEquiv :
    Subgroup.closure ({tetraB, tetraW} : Set (TreeAut (Fin 8))) ≃* DihedralGroup 4 :=
  (MulEquiv.subgroupCongr (by rw [← hElem_two])).trans
    (subgroupHW_mulEquiv (k := 2) (by simp [mem_blackTetra_iff]))

/-- Explicit group isomorphism `⟨c, w⟩ ≃* DihedralGroup 4` sending `c ↦ sr 0` and `w ↦ sr 1`. -/
noncomputable def subgroupCW_mulEquiv :
    Subgroup.closure ({tetraC, tetraW} : Set (TreeAut (Fin 8))) ≃* DihedralGroup 4 :=
  (MulEquiv.subgroupCongr (by rw [← hElem_four])).trans
    (subgroupHW_mulEquiv (k := 4) (by simp [mem_blackTetra_iff]))

/-! ### Exponent-4 Relation for Pairs of Conjugates `w_k, w_s` -/

private lemma gen_mul_pow_four {u v : TreeAut (Fin 8)}
    (hu : u ∈ ({1, tetraA, tetraB, tetraC, tetraW} : Set (TreeAut (Fin 8))))
    (hv : v ∈ ({1, tetraA, tetraB, tetraC, tetraW} : Set (TreeAut (Fin 8)))) :
    (u * v) ^ 4 = 1 := by
  have h4 : ∀ g : TreeAut (Fin 8), g ^ 2 = 1 → g ^ 4 = 1 := fun g hg ↦ by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hg, one_pow]
  have hsq : ∀ g ∈ ({1, tetraA, tetraB, tetraC, tetraW} : Set (TreeAut (Fin 8))), g ^ 2 = 1 := by
    intro g hg; rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp
  have hw : ∀ g ∈ ({1, tetraA, tetraB, tetraC, tetraW} : Set (TreeAut (Fin 8))),
      (tetraW * g) ^ 4 = 1 := fun g hg ↦ by
    rcases hg with rfl | rfl | rfl | rfl | rfl
    · simpa using h4 _ tetraW_sq
    · simpa [hElem_one] using tetraW_mul_hElem_pow_four (k := 1) (by simp [mem_blackTetra_iff])
    · simpa [hElem_two] using tetraW_mul_hElem_pow_four (k := 2) (by simp [mem_blackTetra_iff])
    · simpa [hElem_four] using tetraW_mul_hElem_pow_four (k := 4) (by simp [mem_blackTetra_iff])
    · simp [← sq]
  have hmemH : ∀ g ∈ ({1, tetraA, tetraB, tetraC, tetraW} : Set (TreeAut (Fin 8))),
      g ≠ tetraW → g ∈ cubeGroupH := fun g hg hne ↦ by
    rcases hg with rfl | rfl | rfl | rfl | rfl <;>
      [exact cubeGroupH.one_mem; exact tetraA_mem_cubeGroupH;
       exact tetraB_mem_cubeGroupH; exact tetraC_mem_cubeGroupH; exact absurd rfl hne]
  by_cases huw : u = tetraW
  · subst huw; exact hw v hv
  · by_cases hvw : v = tetraW
    · subst hvw; exact xy_pow_four (hsq u hu) tetraW_sq (hw u hu)
    · exact h4 _ (cubeGroupH_sq _ (cubeGroupH.mul_mem (hmemH u hu huw) (hmemH v hv hvw)))

private lemma restrictLetter_tetraW_mem_gens (x : Fin 8) :
    tetraW.restrictLetter x ∈ ({1, tetraA, tetraB, tetraC, tetraW} : Set (TreeAut (Fin 8))) := by
  fin_cases x <;> simp

private lemma tetraW_mul_wConj_pow_four (d : Fin 8) : (tetraW * wConj d) ^ 4 = 1 := by
  apply treeAut_ext_level1
  · simp [firstLevelPerm_pow, firstLevelPerm_mul]
  · intro x
    have hfl : (tetraW * wConj d).firstLevelPerm = 1 := by simp [firstLevelPerm_mul]
    rw [restrictLetter_pow_of_firstLevelPerm_one hfl, one_restrictLetter, restrictLetter_mul,
      firstLevelPerm_wConj, Equiv.Perm.one_apply, restrictLetter_wConj]
    exact gen_mul_pow_four (restrictLetter_tetraW_mem_gens x)
      (restrictLetter_tetraW_mem_gens (cubeXor d x))

/-- Any product of two conjugates `w_k * w_s` has order dividing `4`. -/
theorem wConj_mul_pow_four (k s : Fin 8) : (wConj k * wConj s) ^ 4 = 1 := by
  have hconj : wConj k * wConj s =
      hElem k * (tetraW * wConj (cubeXor k s)) * (hElem k)⁻¹ := by
    have hk := wConj_conj_hElem k 0; have hs := wConj_conj_hElem k (cubeXor k s)
    simp only [wConj_zero, cubeXor_zero_right, cubeXor_cancel_left] at hk hs
    rw [← hk, ← hs, hElem_inv, show hElem k * tetraW * hElem k *
        (hElem k * wConj (cubeXor k s) * hElem k) =
        hElem k * tetraW * (hElem k * hElem k) * wConj (cubeXor k s) * hElem k by
        simp only [mul_assoc],
      hElem_mul, cubeXor_self, hElem_zero, mul_one]; simp only [mul_assoc]
  rw [hconj, conj_pow, tetraW_mul_wConj_pow_four, mul_one, mul_inv_cancel]

/-! ### Lemma 2: Structure of `B = ⟨a, b, w⟩` and Corollary 3 -/

/-- The involutive automorphism of `DihedralGroup 4` swapping the generating reflections
`sr 0 ↔ sr 1`. -/
def dihedralFlip : MulAut (DihedralGroup 4) where
  toFun | .r i => .r (-i) | .sr i => .sr (1 - i)
  invFun | .r i => .r (-i) | .sr i => .sr (1 - i)
  left_inv x := by cases x <;> simp
  right_inv x := by cases x <;> simp
  map_mul' x y := by cases x <;> cases y <;> simp [sub_eq_add_neg] <;> ring_nf

@[simp] theorem dihedralFlip_r (i : ZMod 4) : dihedralFlip (.r i) = .r (-i) := by rfl
@[simp] theorem dihedralFlip_sr (i : ZMod 4) : dihedralFlip (.sr i) = .sr (1 - i) := by rfl
theorem dihedralFlip_sr_zero : dihedralFlip (.sr 0) = .sr 1 := by simp
theorem dihedralFlip_sr_one : dihedralFlip (.sr 1) = .sr 0 := by simp

@[simp] theorem dihedralFlip_sq : dihedralFlip ^ 2 = 1 := by ext x; cases x <;> simp [sq]
@[simp] theorem dihedralFlip_symm : dihedralFlip.symm = dihedralFlip := by ext x; cases x <;> rfl

private def swapAut : MulAut (DihedralGroup 4 × DihedralGroup 4) := MulEquiv.prodComm
private def flipBothAut : MulAut (DihedralGroup 4 × DihedralGroup 4) :=
  dihedralFlip.prodCongr dihedralFlip

private lemma swapAut_sq : swapAut ^ 2 = 1 := by ext ⟨x, y⟩ <;> rfl
private lemma flipBothAut_sq : flipBothAut ^ 2 = 1 := by
  ext ⟨x, y⟩
  · change dihedralFlip (dihedralFlip x) = x; cases x <;> simp
  · change dihedralFlip (dihedralFlip y) = y; cases y <;> simp

private lemma commute_swapAut_flipBothAut : Commute swapAut flipBothAut := by ext ⟨x, y⟩ <;> rfl

/-- The action `C_2^2 →* MulAut (D_8 × D_8)` for `B = ⟨a, b, w⟩`: the first generator swaps the
two copies, and the second swaps them while applying `dihedralFlip` to both copies. -/
def subgroupBAction :
    Multiplicative (Fin 2 → ZMod 2) →* MulAut (DihedralGroup 4 × DihedralGroup 4) :=
  twoGenC2Hom swapAut (swapAut * flipBothAut) swapAut_sq
    (by rw [commute_swapAut_flipBothAut.mul_pow, swapAut_sq, flipBothAut_sq, one_mul])
    ((Commute.refl swapAut).mul_right commute_swapAut_flipBothAut)

@[simp] theorem subgroupBAction_ofAdd_gen0 (p : DihedralGroup 4 × DihedralGroup 4) :
    subgroupBAction (Multiplicative.ofAdd ![1, 0]) p = (p.2, p.1) := by
  rw [subgroupBAction, twoGenC2Hom_gen0]; rfl

@[simp] theorem subgroupBAction_ofAdd_gen1 (p : DihedralGroup 4 × DihedralGroup 4) :
    subgroupBAction (Multiplicative.ofAdd ![0, 1]) p = (dihedralFlip p.2, dihedralFlip p.1) := by
  rw [subgroupBAction, twoGenC2Hom_gen1]; rfl

@[simp] theorem subgroupBAction_ofAdd_gen01 (p : DihedralGroup 4 × DihedralGroup 4) :
    subgroupBAction (Multiplicative.ofAdd ![1, 1]) p = (dihedralFlip p.1, dihedralFlip p.2) := by
  rw [subgroupBAction, twoGenC2Hom_gen01, ← mul_assoc, ← sq, swapAut_sq, one_mul]; rfl

private lemma not_sameTetra_red_black {a b : Fin 8} (ha : a ∈ redTetra) (hb : b ∈ blackTetra) :
    ¬ sameTetra a b := fun h ↦
  (not_mem_redTetra_iff_mem_blackTetra b).mpr hb ((sameTetra_iff a b).mp h |>.mp ha)

private lemma not_sameTetra_black_red {a b : Fin 8} (ha : a ∈ blackTetra) (hb : b ∈ redTetra) :
    ¬ sameTetra a b := fun h ↦
  (not_mem_redTetra_iff_mem_blackTetra a).mpr ha ((sameTetra_iff a b).mp h |>.mpr hb)

private lemma commute_wConj_red_black {a b : Fin 8} (ha : a ∈ redTetra) (hb : b ∈ blackTetra) :
    Commute (wConj a) (wConj b) :=
  commute_wConj_of_not_sameTetra (not_sameTetra_red_black ha hb)

private lemma threeGen_semidirect_conj {G : Type*} [Group G]
    (fn : DihedralGroup 4 × DihedralGroup 4 →* G) (fg : Multiplicative (Fin 2 → ZMod 2) →* G)
    (hgen : ∀ g ∈ ({Multiplicative.ofAdd ![1, 0], Multiplicative.ofAdd ![0, 1]} :
        Set (Multiplicative (Fin 2 → ZMod 2))),
      ∀ p ∈ ({(.sr 0, 1), (.sr 1, 1), (1, .sr 0), (1, .sr 1)} :
        Set (DihedralGroup 4 × DihedralGroup 4)),
      fn (subgroupBAction g p) = fg g * fn p * (fg g)⁻¹) :
    ∀ g, fn.comp (subgroupBAction g).toMonoidHom = (MulAut.conj (fg g)).toMonoidHom.comp fn := by
  have hchk : ∀ g,
      (∀ p ∈ ({(.sr 0, 1), (.sr 1, 1), (1, .sr 0), (1, .sr 1)} :
        Set (DihedralGroup 4 × DihedralGroup 4)),
        fn (subgroupBAction g p) = fg g * fn p * (fg g)⁻¹) →
      fn.comp (subgroupBAction g).toMonoidHom = (MulAut.conj (fg g)).toMonoidHom.comp fn := by
    intro g hp
    have hl : (fn.comp (subgroupBAction g).toMonoidHom).comp (MonoidHom.inl _ _) =
        ((MulAut.conj (fg g)).toMonoidHom.comp fn).comp (MonoidHom.inl _ _) :=
      dihedral4_hom_ext (by simpa using hp _ (by simp)) (by simpa using hp _ (by simp))
    have hr : (fn.comp (subgroupBAction g).toMonoidHom).comp (MonoidHom.inr _ _) =
        ((MulAut.conj (fg g)).toMonoidHom.comp fn).comp (MonoidHom.inr _ _) :=
      dihedral4_hom_ext (by simpa using hp _ (by simp)) (by simpa using hp _ (by simp))
    apply MonoidHom.ext; rintro ⟨x, y⟩
    rw [show (x, y) = (x, 1) * (1, y) by simp, map_mul, map_mul]
    exact congrArg₂ (· * ·) (DFunLike.congr_fun hl x) (DFunLike.congr_fun hr y)
  let g0 : Multiplicative (Fin 2 → ZMod 2) := Multiplicative.ofAdd ![1, 0]
  let g1 : Multiplicative (Fin 2 → ZMod 2) := Multiplicative.ofAdd ![0, 1]
  have h0 := hchk g0 (hgen g0 (by simp [g0])); have h1 := hchk g1 (hgen g1 (by simp [g1]))
  have h01 : fn.comp (subgroupBAction (g0 * g1)).toMonoidHom =
      (MulAut.conj (fg (g0 * g1))).toMonoidHom.comp fn := by
    apply MonoidHom.ext; intro p
    have ha := DFunLike.congr_fun h0 (subgroupBAction g1 p); have hb := DFunLike.congr_fun h1 p
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, map_mul, MulAut.mul_apply,
      MulAut.conj_apply] at ha hb ⊢
    rw [ha, hb]; group
  have heq : ∀ (g h : Multiplicative (Fin 2 → ZMod 2)),
      Multiplicative.toAdd g 0 = Multiplicative.toAdd h 0 →
      Multiplicative.toAdd g 1 = Multiplicative.toAdd h 1 → g = h := fun g h h0 h1 ↦
    Multiplicative.toAdd.injective (by ext i; fin_cases i <;> assumption)
  intro g
  rcases zmod2_cases (Multiplicative.toAdd g 0) with c0 | c0 <;>
    rcases zmod2_cases (Multiplicative.toAdd g 1) with c1 | c1
  · rw [heq g 1 (by simp [c0]) (by simp [c1])]; apply MonoidHom.ext; intro p; simp
  · rw [heq g g1 (by simp [g1, c0]) (by simp [g1, c1])]; exact h1
  · rw [heq g g0 (by simp [g0, c0]) (by simp [g0, c1])]; exact h0
  · rw [heq g (g0 * g1) (by simp [g0, g1, c0, toAdd_mul]) (by simp [g0, g1, c1, toAdd_mul])]
    exact h01

private lemma firstLevelPerm_dihedral_one {B' : Subgroup (TreeAut (Fin 8))}
    (ψ : DihedralGroup 4 →* B') {a b : Fin 8}
    (h0 : (ψ (.sr 0) : TreeAut (Fin 8)) = wConj a)
    (h1 : (ψ (.sr 1) : TreeAut (Fin 8)) = wConj b) :
    ∀ z, (ψ z : TreeAut (Fin 8)).firstLevelPerm = 1 :=
  DFunLike.congr_fun (dihedral4_hom_ext (f := TreeAut.firstLevelHom.comp (B'.subtype.comp ψ))
    (g := 1) (by simp [h0]) (by simp [h1]))

private lemma restrictLetter_dihedral_one {B' : Subgroup (TreeAut (Fin 8))}
    (ψ : DihedralGroup 4 →* B') {a b x : Fin 8}
    (hfl : ∀ z, (ψ z : TreeAut (Fin 8)).firstLevelPerm = 1)
    (h0 : (ψ (.sr 0) : TreeAut (Fin 8)) = wConj a)
    (h1 : (ψ (.sr 1) : TreeAut (Fin 8)) = wConj b)
    (ha : ¬ sameTetra a x) (hb : ¬ sameTetra b x) :
    ∀ z, (ψ z : TreeAut (Fin 8)).restrictLetter x = 1 :=
  DFunLike.congr_fun (dihedral4_hom_ext (f := restrictLetterHom (B'.subtype.comp ψ) hfl x) (g := 1)
    (by change (ψ (.sr 0) : TreeAut (Fin 8)).restrictLetter x = 1
        rw [h0]; exact restrictLetter_wConj_eq_one_of_not_sameTetra ha)
    (by change (ψ (.sr 1) : TreeAut (Fin 8)).restrictLetter x = 1
        rw [h1]; exact restrictLetter_wConj_eq_one_of_not_sameTetra hb))

private lemma threeGen_injective {k₁ k₂ r : Fin 8} (hk₁ : k₁ ∈ blackTetra) (hk₂ : k₂ ∈ blackTetra)
    (hr : r ∈ blackTetra) (hd_red : cubeXor k₁ k₂ ∈ redTetra) (hd_ne : cubeXor k₁ k₂ ≠ 0)
    (hwd_r : tetraW.restrictLetter (cubeXor k₁ k₂) = hElem r) {B' : Subgroup (TreeAut (Fin 8))}
    {ψ₁ ψ₂ : DihedralGroup 4 →* B'} {fg : Multiplicative (Fin 2 → ZMod 2) →* B'}
    (hψ₁0 : (ψ₁ (.sr 0) : TreeAut (Fin 8)) = wConj (cubeXor k₁ k₂))
    (hψ₁1 : (ψ₁ (.sr 1) : TreeAut (Fin 8)) = wConj 0)
    (hψ₂0 : (ψ₂ (.sr 0) : TreeAut (Fin 8)) = wConj k₂)
    (hψ₂1 : (ψ₂ (.sr 1) : TreeAut (Fin 8)) = wConj k₁)
    (hfg_val : ∀ g, (fg g : TreeAut (Fin 8)) =
      hElem k₁ ^ (Multiplicative.toAdd g 0).val * hElem k₂ ^ (Multiplicative.toAdd g 1).val)
    {x y : DihedralGroup 4} {g : Multiplicative (Fin 2 → ZMod 2)}
    (h1 : (ψ₁ x : TreeAut (Fin 8)) * (ψ₂ y : TreeAut (Fin 8)) * (fg g : TreeAut (Fin 8)) = 1) :
    x = 1 ∧ y = 1 ∧ g = 1 := by
  have hk₁_not := (not_mem_redTetra_iff_mem_blackTetra k₁).mpr hk₁
  have hk₂_not := (not_mem_redTetra_iff_mem_blackTetra k₂).mpr hk₂
  have h0_red : (0 : Fin 8) ∈ redTetra := by simp [mem_redTetra_iff]
  have hfl₁ := firstLevelPerm_dihedral_one ψ₁ hψ₁0 hψ₁1
  have hfl₂ := firstLevelPerm_dihedral_one ψ₂ hψ₂0 hψ₂1
  have hg1 : g = 1 := by
    have h0 := DFunLike.congr_fun
      (by simpa [firstLevelPerm_mul, hfl₁ x, hfl₂ y] using congrArg TreeAut.firstLevelPerm h1 :
        (fg g : TreeAut (Fin 8)).firstLevelPerm = 1) 0
    simp only [Equiv.Perm.one_apply, hfg_val] at h0
    have hv1 : (1 : ZMod 2).val = 1 := rfl; have hv0 : (0 : ZMod 2).val = 0 := rfl
    rcases zmod2_cases (Multiplicative.toAdd g 0) with c0 | c0 <;>
      rcases zmod2_cases (Multiplicative.toAdd g 1) with c1 | c1
    · apply Multiplicative.toAdd.injective; ext i; fin_cases i <;> simp [c0, c1]
    · exact absurd (by simpa [c0, c1, hv0, hv1] using h0) (fun h : k₂ = 0 ↦ hk₂_not (h ▸ h0_red))
    · exact absurd (by simpa [c0, c1, hv0, hv1] using h0) (fun h : k₁ = 0 ↦ hk₁_not (h ▸ h0_red))
    · exact absurd (by simpa [c0, c1, hv0, hv1] using h0) hd_ne
  subst hg1; rw [map_one, Subgroup.coe_one, mul_one] at h1
  have hψ₂_0 := restrictLetter_dihedral_one ψ₂ hfl₂ hψ₂0 hψ₂1
    (not_sameTetra_black_red hk₂ h0_red) (not_sameTetra_black_red hk₁ h0_red)
  have hψ₁_k₁ := restrictLetter_dihedral_one ψ₁ hfl₁ hψ₁0 hψ₁1
    (not_sameTetra_red_black hd_red hk₁) (not_sameTetra_red_black h0_red hk₁)
  have htriv : ∀ (ψ : DihedralGroup 4 →* B')
      (hfl : ∀ z, (ψ z : TreeAut (Fin 8)).firstLevelPerm = 1) (v : Fin 8) (z : DihedralGroup 4),
      (ψ (.sr 0) : TreeAut (Fin 8)).restrictLetter v = hElem r →
      (ψ (.sr 1) : TreeAut (Fin 8)).restrictLetter v = tetraW →
      (ψ z : TreeAut (Fin 8)).restrictLetter v = 1 → z = 1 := fun ψ hfl v z h0 h1 hz ↦ by
    have heq : restrictLetterHom (B'.subtype.comp ψ) hfl v =
        (Subgroup.closure ({hElem r, tetraW} : Set (TreeAut (Fin 8)))).subtype.comp
          (dihedral4ToHW hr) :=
      dihedral4_hom_ext (by simpa [restrictLetterHom, dihedral4ToHW] using h0)
        (by simpa [restrictLetterHom, dihedral4ToHW] using h1)
    exact dihedral4ToHW_injective hr (Subtype.ext
      (by simpa [restrictLetterHom] using (DFunLike.congr_fun heq z).symm.trans hz))
  refine ⟨htriv ψ₁ hfl₁ 0 x (by simp [hψ₁0, hwd_r]) (by simp [hψ₁1]) ?_,
    htriv ψ₂ hfl₂ k₁ y (by simp [hψ₂0, cubeXor_comm k₂ k₁, hwd_r]) (by simp [hψ₂1]) ?_, rfl⟩
  · simpa [restrictLetter_mul, hfl₂ y, hψ₂_0 y] using
      congrArg (fun g : TreeAut (Fin 8) ↦ g.restrictLetter 0) h1
  · simpa [restrictLetter_mul, hfl₂ y, hψ₁_k₁ x] using
      congrArg (fun g : TreeAut (Fin 8) ↦ g.restrictLetter k₁) h1

private lemma threeGenSubgroup_mulEquiv_aux {k₁ k₂ : Fin 8} (hk₁ : k₁ ∈ blackTetra)
    (hk₂ : k₂ ∈ blackTetra) (hne : k₁ ≠ k₂) :
    Nonempty (Subgroup.closure ({hElem k₁, hElem k₂, tetraW} : Set (TreeAut (Fin 8))) ≃*
      SemidirectProduct (DihedralGroup 4 × DihedralGroup 4)
        (Multiplicative (Fin 2 → ZMod 2)) subgroupBAction) := by
  set B' : Subgroup (TreeAut (Fin 8)) := Subgroup.closure {hElem k₁, hElem k₂, tetraW}
  set d : Fin 8 := cubeXor k₁ k₂
  have hk₁B : hElem k₁ ∈ B' := Subgroup.subset_closure (by simp)
  have hk₂B : hElem k₂ ∈ B' := Subgroup.subset_closure (by simp)
  have hwB : tetraW ∈ B' := Subgroup.subset_closure (by simp)
  have hdB : hElem d ∈ B' := hElem_mul k₁ k₂ ▸ B'.mul_mem hk₁B hk₂B
  have hw_mem : ∀ k : Fin 8, hElem k ∈ B' → wConj k ∈ B' := fun k hk ↦ by
    rw [wConj_def]; exact B'.mul_mem (B'.mul_mem (B'.inv_mem hk) hwB) hk
  have h0_red : (0 : Fin 8) ∈ redTetra := by simp [mem_redTetra_iff]
  have hd_red : d ∈ redTetra := (sameTetra_iff_cubeXor_mem_redTetra k₁ k₂).mp
    ((sameTetra_iff k₁ k₂).mpr (iff_of_false ((not_mem_redTetra_iff_mem_blackTetra k₁).mpr hk₁)
      ((not_mem_redTetra_iff_mem_blackTetra k₂).mpr hk₂)))
  have hd_ne : d ≠ 0 := fun h0 ↦ hne
    (by simpa [d] using (congrArg (cubeXor k₁) h0).symm : k₁ = k₂)
  obtain ⟨r, hr_black, hwd_r⟩ : ∃ r ∈ blackTetra, tetraW.restrictLetter d = hElem r := by
    rw [mem_redTetra_iff] at hd_red
    rcases hd_red with h0 | h3 | h5 | h6
    · exact absurd h0 hd_ne
    · exact ⟨1, by simp [mem_blackTetra_iff], by rw [h3]; simp⟩
    · exact ⟨2, by simp [mem_blackTetra_iff], by rw [h5]; simp⟩
    · exact ⟨4, by simp [mem_blackTetra_iff], by rw [h6]; simp⟩
  let ψ₁ : DihedralGroup 4 →* B' :=
    dihedral4Lift ⟨wConj d, hw_mem d hdB⟩ ⟨wConj 0, by simpa using hwB⟩
      (Subtype.ext (wConj_sq d)) (Subtype.ext (wConj_sq 0)) (Subtype.ext (wConj_mul_pow_four 0 d))
  let ψ₂ : DihedralGroup 4 →* B' :=
    dihedral4Lift ⟨wConj k₂, hw_mem k₂ hk₂B⟩ ⟨wConj k₁, hw_mem k₁ hk₁B⟩
      (Subtype.ext (wConj_sq k₂)) (Subtype.ext (wConj_sq k₁))
      (Subtype.ext (wConj_mul_pow_four k₁ k₂))
  have hψ_comm : ∀ x y : DihedralGroup 4, Commute (ψ₁ x) (ψ₂ y) := fun x y ↦
    (dihedral4_commute_of_gens ψ₂
      (dihedral4_commute_of_gens ψ₁
        (Subtype.ext (by simpa [ψ₁, ψ₂] using (commute_wConj_red_black hd_red hk₂).eq))
        (Subtype.ext (by simpa [ψ₁, ψ₂] using (commute_wConj_red_black h0_red hk₂).eq)) x).symm
      (dihedral4_commute_of_gens ψ₁
        (Subtype.ext (by simpa [ψ₁, ψ₂] using (commute_wConj_red_black hd_red hk₁).eq))
        (Subtype.ext (by simpa [ψ₁, ψ₂] using (commute_wConj_red_black h0_red hk₁).eq)) x).symm
      y).symm
  let fn : DihedralGroup 4 × DihedralGroup 4 →* B' :=
    { toFun p := ψ₁ p.1 * ψ₂ p.2, map_one' := by simp
      map_mul' p q := by simp only [Prod.fst_mul, Prod.snd_mul, map_mul]
                         exact mul_comm_four (hψ_comm q.1 p.2) }
  let fg : Multiplicative (Fin 2 → ZMod 2) →* B' :=
    twoGenC2Hom ⟨hElem k₁, hk₁B⟩ ⟨hElem k₂, hk₂B⟩ (Subtype.ext (hElem_sq k₁))
      (Subtype.ext (hElem_sq k₂)) (Subtype.ext (commute_hElem k₁ k₂).eq)
  have hconj_w : ∀ s t : Fin 8, hElem s * wConj t * hElem s = wConj (cubeXor s t) :=
    fun s t ↦ by simpa [hElem_inv] using wConj_conj_hElem s t
  have hfg0 : fg (Multiplicative.ofAdd ![1, 0]) = ⟨hElem k₁, hk₁B⟩ := twoGenC2Hom_gen0 _ _ _ _ _
  have hfg1 : fg (Multiplicative.ofAdd ![0, 1]) = ⟨hElem k₂, hk₂B⟩ := twoGenC2Hom_gen1 _ _ _ _ _
  have hconj : ∀ g, fn.comp (subgroupBAction g).toMonoidHom =
      (MulAut.conj (fg g)).toMonoidHom.comp fn :=
    threeGen_semidirect_conj fn fg fun g hg p hp ↦ by
      rcases hg with rfl | rfl
      · rcases hp with rfl | rfl | rfl | rfl <;> apply Subtype.ext <;>
          simp [fn, ψ₁, ψ₂, hfg0, -wConj_zero, hconj_w, d]
      · rcases hp with rfl | rfl | rfl | rfl <;> apply Subtype.ext <;>
          simp [fn, ψ₁, ψ₂, hfg1, -wConj_zero, hconj_w, d, cubeXor_comm k₁ k₂]
  let F := SemidirectProduct.lift fn fg hconj
  have hsurj : Function.Surjective F := fun ⟨_, hg⟩ ↦
    Subgroup.closure_induction (p := fun x hx ↦ ∃ q, F q = ⟨x, hx⟩)
      (fun _ hx ↦ by
        rcases hx with rfl | rfl | rfl
        · exact ⟨SemidirectProduct.inr (Multiplicative.ofAdd ![1, 0]), by simp [F, hfg0]⟩
        · exact ⟨SemidirectProduct.inr (Multiplicative.ofAdd ![0, 1]), by simp [F, hfg1]⟩
        · exact ⟨SemidirectProduct.inl (.sr 1, 1), by simp [F, fn, ψ₁]⟩)
      ⟨1, map_one _⟩
      (fun _ _ _ _ ⟨q₁, h₁⟩ ⟨q₂, h₂⟩ ↦ ⟨q₁ * q₂, by rw [map_mul, h₁, h₂]; rfl⟩)
      (fun _ _ ⟨q, hq⟩ ↦ ⟨q⁻¹, by rw [map_inv, hq]; rfl⟩) hg
  have hinj : Function.Injective F := by
    rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
    rintro ⟨⟨x, y⟩, g⟩ hq
    obtain ⟨rfl, rfl, rfl⟩ := threeGen_injective (ψ₁ := ψ₁) (ψ₂ := ψ₂) (fg := fg)
      hk₁ hk₂ hr_black hd_red hd_ne hwd_r (by simp [ψ₁, d]) (by simp [ψ₁]) (by simp [ψ₂])
      (by simp [ψ₂]) (fun q ↦ by simp [fg, twoGenC2Hom])
      (by simpa [F, SemidirectProduct.lift, fn] using congrArg Subtype.val hq)
    rfl
  exact ⟨(MulEquiv.ofBijective F ⟨hinj, hsurj⟩).symm⟩

/-- The three-generator subgroup `B = ⟨a, b, w⟩ ≤ TreeAut (Fin 8)`. -/
def subgroupB : Subgroup (TreeAut (Fin 8)) := Subgroup.closure {tetraA, tetraB, tetraW}
theorem subgroupB_def : subgroupB = Subgroup.closure {tetraA, tetraB, tetraW} := by rfl
theorem tetraA_mem_subgroupB : tetraA ∈ subgroupB := Subgroup.subset_closure (by simp)
theorem tetraB_mem_subgroupB : tetraB ∈ subgroupB := Subgroup.subset_closure (by simp)
theorem tetraW_mem_subgroupB : tetraW ∈ subgroupB := Subgroup.subset_closure (by simp)

/-- Explicit group isomorphism
`B = ⟨a, b, w⟩ ≃* (DihedralGroup 4 × DihedralGroup 4) ⋊[subgroupBAction] C_2^2`. -/
noncomputable def subgroupB_mulEquiv :
    subgroupB ≃* SemidirectProduct (DihedralGroup 4 × DihedralGroup 4)
      (Multiplicative (Fin 2 → ZMod 2)) subgroupBAction :=
  (MulEquiv.subgroupCongr (by rw [subgroupB_def, ← hElem_one, ← hElem_two])).trans
    (Classical.choice (threeGenSubgroup_mulEquiv_aux (k₁ := 1) (k₂ := 2)
      (by simp [mem_blackTetra_iff]) (by simp [mem_blackTetra_iff]) (by decide)))

private lemma semidirectB_card :
    Nat.card (SemidirectProduct (DihedralGroup 4 × DihedralGroup 4)
      (Multiplicative (Fin 2 → ZMod 2)) subgroupBAction) = 256 := by
  rw [Nat.card_congr SemidirectProduct.equivProd, Nat.card_prod, Nat.card_prod,
    DihedralGroup.nat_card, Nat.card_congr Multiplicative.toAdd]; simp

/-- The subgroup `subgroupB = ⟨a, b, w⟩` has order `256`. -/
theorem subgroupB_card : Nat.card subgroupB = 256 := by
  rw [Nat.card_congr subgroupB_mulEquiv.toEquiv, semidirectB_card]

private lemma finite_isPGroup_two_of_mulEquiv_semidirectB {K : Type*} [Group K]
    (e : K ≃* SemidirectProduct (DihedralGroup 4 × DihedralGroup 4)
      (Multiplicative (Fin 2 → ZMod 2)) subgroupBAction) : Finite K ∧ IsPGroup 2 K := by
  have : Finite (SemidirectProduct (DihedralGroup 4 × DihedralGroup 4)
      (Multiplicative (Fin 2 → ZMod 2)) subgroupBAction) :=
    Finite.of_equiv ((DihedralGroup 4 × DihedralGroup 4) × (Fin 2 → ZMod 2))
      ((Equiv.prodCongr (Equiv.refl _) Multiplicative.ofAdd).trans SemidirectProduct.equivProd.symm)
  exact ⟨Finite.of_equiv _ e.symm.toEquiv,
    IsPGroup.of_card (n := 8) (by rw [Nat.card_congr e.toEquiv, semidirectB_card]; rfl)⟩

/-- The subgroup `subgroupB = ⟨a, b, w⟩` is a finite 2-group. -/
theorem subgroupB_finite_isPGroup_two : Finite subgroupB ∧ IsPGroup 2 subgroupB :=
  finite_isPGroup_two_of_mulEquiv_semidirectB subgroupB_mulEquiv

private lemma finite_isPGroup_two_of_le {K L : Subgroup (TreeAut (Fin 8))} (hKL : K ≤ L)
    (hL : Finite L ∧ IsPGroup 2 L) : Finite K ∧ IsPGroup 2 K :=
  ⟨@Finite.of_injective K L hL.1 (Subgroup.inclusion hKL) (Subgroup.inclusion_injective hKL),
    hL.2.of_injective (Subgroup.inclusion hKL) (Subgroup.inclusion_injective hKL)⟩

/-- Every proper subset of the generating set `{w, a, b, c}` of the tetrahedron group generates a
finite 2-group. -/
theorem proper_subset_generators_finite_isPGroup_two {S : Set (TreeAut (Fin 8))}
    (hS : S ⊂ ({tetraW, tetraA, tetraB, tetraC} : Set (TreeAut (Fin 8)))) :
    Finite (Subgroup.closure S) ∧ IsPGroup 2 (Subgroup.closure S) := by
  have ⟨g, hg, hgS⟩ : ∃ g ∈ ({tetraW, tetraA, tetraB, tetraC} : Set (TreeAut (Fin 8))), g ∉ S := by
    by_contra hall; push Not at hall; exact hS.2 (fun x hx ↦ hall x hx)
  have hcl : ∀ T : Set (TreeAut (Fin 8)),
      (∀ x ∈ ({tetraW, tetraA, tetraB, tetraC} : Set (TreeAut (Fin 8))), x ≠ g → x ∈ T) →
      Subgroup.closure S ≤ Subgroup.closure T := fun T hT ↦
    Subgroup.closure_mono fun x hx ↦ hT x (hS.1 hx) (fun h ↦ hgS (h ▸ hx))
  have h3 : ∀ (k₁ k₂ : Fin 8), k₁ ∈ blackTetra → k₂ ∈ blackTetra → k₁ ≠ k₂ →
      (∀ x ∈ ({tetraW, tetraA, tetraB, tetraC} : Set (TreeAut (Fin 8))),
        x ≠ g → x ∈ ({hElem k₁, hElem k₂, tetraW} : Set (TreeAut (Fin 8)))) →
      Finite (Subgroup.closure S) ∧ IsPGroup 2 (Subgroup.closure S) := fun k₁ k₂ h1 h2 hne' hT ↦ by
    obtain ⟨e⟩ := threeGenSubgroup_mulEquiv_aux h1 h2 hne'
    exact finite_isPGroup_two_of_le (hcl _ hT) (finite_isPGroup_two_of_mulEquiv_semidirectB e)
  rcases hg with rfl | rfl | rfl | rfl
  · refine finite_isPGroup_two_of_le (L := cubeGroupH)
      (by rw [cubeGroupH_def]; exact hcl _ fun _ hx h ↦ by
            rcases hx with rfl | rfl | rfl | rfl <;> [exact (h rfl).elim; simp; simp; simp])
      ⟨Finite.of_equiv (Fin 8)
        ((cubeToVec.trans Multiplicative.ofAdd).trans cubeGroupH_mulEquiv.symm.toEquiv),
       IsPGroup.of_card (n := 3) (by rw [cubeGroupH_card]; rfl)⟩
  · exact h3 2 4 (by simp [mem_blackTetra_iff]) (by simp [mem_blackTetra_iff]) (by decide)
      fun _ hx h ↦ by rcases hx with rfl | rfl | rfl | rfl <;> [simp; cases h rfl; simp; simp]
  · exact h3 1 4 (by simp [mem_blackTetra_iff]) (by simp [mem_blackTetra_iff]) (by decide)
      fun _ hx h ↦ by rcases hx with rfl | rfl | rfl | rfl <;> [simp; simp; cases h rfl; simp]
  · exact h3 1 2 (by simp [mem_blackTetra_iff]) (by simp [mem_blackTetra_iff]) (by decide)
      fun _ hx h ↦ by rcases hx with rfl | rfl | rfl | rfl <;> [simp; simp; simp; cases h rfl]

/-! ### Lemma 5: Subgroups `⟨w_k, w_s⟩` -/

/-- The subgroup `W = ⟨w_k, w_s⟩ ≤ TreeAut (Fin 8)` generated by two conjugates of `w`. -/
def wPairSubgroup (k s : Fin 8) : Subgroup (TreeAut (Fin 8)) := Subgroup.closure {wConj k, wConj s}
theorem wPairSubgroup_def (k s : Fin 8) :
    wPairSubgroup k s = Subgroup.closure {wConj k, wConj s} := by rfl
theorem wConj_left_mem_wPairSubgroup (k s : Fin 8) : wConj k ∈ wPairSubgroup k s :=
  Subgroup.subset_closure (by simp)
theorem wConj_right_mem_wPairSubgroup (k s : Fin 8) : wConj s ∈ wPairSubgroup k s :=
  Subgroup.subset_closure (by simp)

private def dihedral4ToWPair (k s : Fin 8) : DihedralGroup 4 →* wPairSubgroup k s :=
  dihedral4Lift
    ⟨wConj k, wConj_left_mem_wPairSubgroup k s⟩ ⟨wConj s, wConj_right_mem_wPairSubgroup k s⟩
    (Subtype.ext (wConj_sq k)) (Subtype.ext (wConj_sq s)) (Subtype.ext (wConj_mul_pow_four s k))

private lemma dihedral4ToWPair_surjective (k s : Fin 8) :
    Function.Surjective (dihedral4ToWPair k s) :=
  dihedral4Lift_surjective_closure (wConj_sq k) (wConj_sq s) (wConj_mul_pow_four s k)

/-- For any `k, s ∈ Fin 8`, the subgroup `⟨w_k, w_s⟩` is a finite 2-group. -/
theorem wPairSubgroup_finite_isPGroup_two (k s : Fin 8) :
    Finite (wPairSubgroup k s) ∧ IsPGroup 2 (wPairSubgroup k s) :=
  ⟨Finite.of_surjective (dihedral4ToWPair k s) (dihedral4ToWPair_surjective k s),
    isPGroup_two_dihedral4.of_surjective (dihedral4ToWPair k s) (dihedral4ToWPair_surjective k s)⟩

/-- Every element of `⟨w_k, w_s⟩` satisfies `g ^ 4 = 1`. -/
theorem wPairSubgroup_pow_four (k s : Fin 8) {g : TreeAut (Fin 8)} (hg : g ∈ wPairSubgroup k s) :
    g ^ 4 = 1 := by
  obtain ⟨d, hd⟩ := dihedral4ToWPair_surjective k s ⟨g, hg⟩
  exact congrArg Subtype.val (by rw [← hd, ← map_pow, dihedral4_pow_four, map_one] :
    (⟨g, hg⟩ : wPairSubgroup k s) ^ 4 = 1)

end Papers.arxiv_2504_00838
