module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarah Klanderman, Chloe Lewis, Harlea
   Monson, Koki Shibata, Danika Van Niel, "Characterizing Transfer Systems for Non-Abelian
   Groups", arXiv:2511.13439 (v2), https://arxiv.org/abs/2511.13439v2. Original paper copyright
   (c) 2025-2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.GroupTheory.SpecificGroups.DihedralSubgroup
public import Mathlib.Algebra.IsPrimePow
public import Mathlib.Data.Nat.Factorization.Defs
public import Papers.arxiv_2511_13439.WidthTheory

import PaperLib.GroupTheory.SpecificGroups.DihedralPermutability
import Mathlib.Data.Nat.Factorization.PrimePow
import TauCeti.Data.ZMod.Two

/-!
# Losslessness, Meet-Irreducible Subgroups, and Transfer Width of Finite Dihedral Groups

Losslessness, subgroup-lattice meet formulas, conjugacy orbits, meet-irreducible subgroup
classification, explicit minimal generating sets, and transfer width of `DihedralGroup n`:

1. **Shared helpers**: `infIrred_of_lt_of_forall_gt_le`, `natCard_image_orbit_eq`,
   `zpowers_pow_div_le_iff`, `factorization_two_pow_mul_prod`, `dihedralNonRotIndex_card`.
2. **Subgroup meets and losslessness**: inclusion/meet laws for rotation and
   `DihedralGroup.dihedralSubgroup` subgroups, `normalizer_dihedral_of_not_le_rotations`,
   `exists_normalizer_conj_eq_dihedralGroup`, and `isLossless_dihedralGroup`.
3. **Meet-irreducible classification and orbits**: `infIrred_dihedralRotations`,
   `infIrred_iff_eq_rotations_of_le_dihedralRotations`, `infIrred_dihedralSubgroup_iff`,
   `isMeetIrreducible_dihedralSubgroup_iff`, parity orbit theorems, and `dihedralNonRotRep`.
4. **Width of `DihedralGroup n` and $D_{36}$**: `transferWidth_dihedralGroup`,
   `transferWidth_dihedralGroup_of_eq_two_pow_mul_prod`, `dihedralMinimalGeneratingSet`,
   `isMinimalGeneratingSet_top_dihedralMinimalGeneratingSet`,
   `not_isMeetIrreducible_dihedralSubgroup_thirtySix_six`, `transferWidth_dihedralGroup_thirtySix`.

## Main declarations

- `infIrred_of_lt_of_forall_gt_le`, `natCard_image_orbit_eq`, `zpowers_pow_div_le_iff`,
  `factorization_two_pow_mul_prod`, `dihedralNonRotIndex_card`
- `normalizer_dihedral_of_not_le_rotations`, `exists_normalizer_conj_eq_dihedralGroup`,
  `isLossless_dihedralGroup`, `zpowers_r_div_le_iff`, `dihedralSubgroup_le_iff`,
  `zpowers_r_div_inf`, `dihedralSubgroup_inf_same`, `dihedralSubgroup_inf_zpowers_r_div`,
  `dihedralSubgroup_inf_eq_of_sr_mem`, `dihedralSubgroup_inf_eq_zpowers_of_not_sr_mem`,
  `conjAct_r_smul_dihedralSubgroup`, `conjAct_sr_smul_dihedralSubgroup`
- `infIrred_dihedralRotations`, `infIrred_iff_eq_rotations_of_le_dihedralRotations`,
  `infIrred_dihedralSubgroup_iff`, `isMeetIrreducible_dihedralSubgroup_iff`,
  `mem_orbit_dihedralSubgroup_of_odd`, `mem_orbit_dihedralSubgroup_iff_of_even`,
  `orbit_dihedralSubgroup_zero_ne_one_of_even`, `dihedralNonRotRep`, `dihedralNonRotRep_dvd`,
  `dihedralNonRotRep_mem`, `dihedralNonRotRep_surj`, `dihedralNonRotRep_inj`
- `card_infIrred_orbits_dihedralGroup`, `transferWidth_dihedralGroup`,
  `transferWidth_dihedralGroup_of_eq_two_pow_mul_prod`, `dihedralMinimalGeneratingSet`,
  `isMinimalGeneratingSet_top_dihedralMinimalGeneratingSet`,
  `not_isMeetIrreducible_dihedralSubgroup_thirtySix_six`, `transferWidth_dihedralGroup_thirtySix`

## Source correspondence

- `Characterizing_Transfer_Systems_for_Non_Abelian_Groups.tex`
  (arXiv:2511.13439v2):
  - Losslessness of dihedral groups (line 183): `normalizer_dihedral_of_not_le_rotations`,
    `exists_normalizer_conj_eq_dihedralGroup`, `isLossless_dihedralGroup`.
  - `\label{thm: dihedral width}` (`\label{sec: dihedral and quats}`, lines 649–651, 815–842):
    `dihedralSubgroup_le_iff`, `dihedralSubgroup_inf_same`, `dihedralSubgroup_inf_zpowers_r_div`,
    `infIrred_dihedralRotations`, `infIrred_iff_eq_rotations_of_le_dihedralRotations`,
    `infIrred_dihedralSubgroup_iff`, `isMeetIrreducible_dihedralSubgroup_iff`,
    `mem_orbit_dihedralSubgroup_of_odd`, `mem_orbit_dihedralSubgroup_iff_of_even`,
    `dihedralMinimalGeneratingSet`, `isMinimalGeneratingSet_top_dihedralMinimalGeneratingSet`,
    `transferWidth_dihedralGroup`, `transferWidth_dihedralGroup_of_eq_two_pow_mul_prod`.
  - `\label{ex: dihedral example}` ($D_{36}$, lines 655–808):
    `not_isMeetIrreducible_dihedralSubgroup_thirtySix_six`, `transferWidth_dihedralGroup_thirtySix`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2511_13439

open DihedralGroup
open scoped Pointwise

/-! ### 1. Shared Order, Arithmetic, and Orbit-Counting Helpers -/

/-- If `a < u` and every element strictly above `a` lies above `u`, then `a` is meet-irreducible. -/
theorem infIrred_of_lt_of_forall_gt_le {α : Type*} [SemilatticeInf α] {a u : α}
    (hau : a < u) (hmin : ∀ m, a < m → u ≤ m) : InfIrred a := by
  refine ⟨fun hmax ↦ hau.not_ge (hmax hau.le), fun b c hbc ↦ ?_⟩; by_contra! hne
  exact hau.not_ge ((le_inf (hmin b (lt_of_le_of_ne (hbc ▸ inf_le_left) hne.1.symm))
    (hmin c (lt_of_le_of_ne (hbc ▸ inf_le_right) hne.2.symm))).trans hbc.le)

/-- Counting `ConjAct G`-orbits of a subgroup set `S` via an orbit-bijective transversal. -/
theorem natCard_image_orbit_eq {G : Type*} [Group G] {ι : Type*}
    (S : Set (Subgroup G)) (rep : ι → Subgroup G) (hmem : ∀ i, rep i ∈ S)
    (hsurj : ∀ H ∈ S, ∃ i, MulAction.orbit (ConjAct G) (rep i) = MulAction.orbit (ConjAct G) H)
    (hinj : Function.Injective (fun i ↦ MulAction.orbit (ConjAct G) (rep i))) :
    Nat.card ((fun H : Subgroup G ↦ MulAction.orbit (ConjAct G) H) '' S) = Nat.card ι := by
  have hrange : Set.range (fun i ↦ MulAction.orbit (ConjAct G) (rep i)) =
      (fun H : Subgroup G ↦ MulAction.orbit (ConjAct G) H) '' S := by
    ext c; simp only [Set.mem_range, Set.mem_image]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨rep i, hmem i, hi⟩, fun ⟨H, hH, hc⟩ ↦ hc ▸ hsurj H hH⟩
  rw [← hrange]; exact (Nat.card_congr (Equiv.ofInjective _ hinj)).symm

private lemma div_eq_mul_div_of_dvd {n a b : ℕ} (hn : 0 < n) (ha : a ∣ b) (hb : b ∣ n) :
    n / a = (n / b) * (b / a) := by
  refine mul_left_cancel₀ (Nat.pos_of_dvd_of_pos (ha.trans hb) hn).ne' ?_
  rw [Nat.mul_div_cancel' (ha.trans hb), mul_left_comm, Nat.mul_div_cancel' ha,
    mul_comm (n / b) b, Nat.mul_div_cancel' hb]

/-- For `orderOf g = N > 0` and `d₁, d₂ ∣ N`, `zpowers (g ^ (N / d₁)) ≤ zpowers (g ^ (N / d₂))` iff
`d₁ ∣ d₂`. -/
theorem zpowers_pow_div_le_iff {G : Type*} [Group G] [Finite G] {g : G} {N d₁ d₂ : ℕ}
    (hord : orderOf g = N) (hN : 0 < N) (hd₁ : d₁ ∣ N) (hd₂ : d₂ ∣ N) :
    Subgroup.zpowers (g ^ (N / d₁)) ≤ Subgroup.zpowers (g ^ (N / d₂)) ↔ d₁ ∣ d₂ := by
  have hcard : ∀ {d : ℕ}, d ∣ N → Nat.card (Subgroup.zpowers (g ^ (N / d))) = d := fun hd ↦ by
    rw [Nat.card_zpowers, orderOf_pow, hord, Nat.gcd_eq_right (Nat.div_dvd_of_dvd hd),
      Nat.div_div_self hd hN.ne']
  refine ⟨fun hle ↦ ?_, fun h12 ↦ Subgroup.zpowers_le.mpr ?_⟩
  · have := Subgroup.card_dvd_of_le hle; rwa [hcard hd₁, hcard hd₂] at this
  · exact Subgroup.mem_zpowers_iff.mpr
      ⟨(d₂ / d₁ : ℕ), by rw [zpow_natCast, ← pow_mul, ← div_eq_mul_div_of_dvd hN h12 hd₂]⟩

/-- For `n = 2 ^ m * ∏ ℓ : Fin k, p ℓ ^ i ℓ` with distinct odd primes `p ℓ`, `n.factorization 2 = m`
and the sum of odd prime-power exponents of `n` equals `∑ ℓ, i ℓ`. -/
theorem factorization_two_pow_mul_prod {n m k : ℕ} {p : Fin k → ℕ} {i : Fin k → ℕ}
    (hp_inj : Function.Injective p) (hp_prime : ∀ ℓ, (p ℓ).Prime ∧ p ℓ ≠ 2)
    (hfac : n = 2 ^ m * ∏ ℓ : Fin k, p ℓ ^ i ℓ) :
    n.factorization 2 = m ∧
      ∑ q ∈ n.primeFactors.erase 2, n.factorization q = ∑ ℓ : Fin k, i ℓ := by
  have hprod_ne : ∏ ℓ : Fin k, p ℓ ^ i ℓ ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun ℓ _ ↦ pow_ne_zero _ (hp_prime ℓ).1.ne_zero
  have hfac_fn : ∀ q : ℕ,
      n.factorization q = (if 2 = q then m else 0) + ∑ ℓ : Fin k, if p ℓ = q then i ℓ else 0 := by
    intro q
    rw [hfac, Nat.factorization_mul (pow_ne_zero m (by decide)) hprod_ne, Finsupp.coe_add,
      Pi.add_apply, Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
      Nat.Prime.factorization Nat.prime_two, Finsupp.single_apply,
      Nat.factorization_prod_apply fun ℓ _ ↦ pow_ne_zero _ (hp_prime ℓ).1.ne_zero]
    simp only [mul_ite, mul_one, mul_zero]; congr 1; refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
      (hp_prime ℓ).1.factorization, Finsupp.single_apply, mul_ite, mul_one, mul_zero]
  refine ⟨by rw [hfac_fn 2]; simp [fun ℓ ↦ (hp_prime ℓ).2], ?_⟩
  have hsub : n.primeFactors.erase 2 ⊆ Finset.image p Finset.univ := fun q hq ↦ by
    have hq_fac : n.factorization q ≠ 0 := by
      rw [← Finsupp.mem_support_iff, Nat.support_factorization]; exact (Finset.mem_erase.mp hq).2
    have h2q : 2 ≠ q := fun h ↦ (Finset.mem_erase.mp hq).1 h.symm
    rw [hfac_fn q] at hq_fac; simp only [h2q, ↓reduceIte, zero_add] at hq_fac
    obtain ⟨ℓ, -, hℓ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq_fac
    exact Finset.mem_image.mpr ⟨ℓ, Finset.mem_univ ℓ, by by_contra hne; simp [hne] at hℓ⟩
  have hzero_off : ∀ q ∈ Finset.image p Finset.univ, q ∉ n.primeFactors.erase 2 →
      n.factorization q = 0 := fun q hq_img hq_not ↦ by
    obtain ⟨ℓ, -, rfl⟩ := Finset.mem_image.mp hq_img
    have hnot : p ℓ ∉ n.primeFactors := fun h ↦ hq_not (Finset.mem_erase.mpr ⟨(hp_prime ℓ).2, h⟩)
    rwa [← Nat.support_factorization, Finsupp.notMem_support_iff] at hnot
  rw [Finset.sum_subset hsub hzero_off, Finset.sum_image fun a _ b _ hab ↦ hp_inj hab]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_; rw [hfac_fn (p ℓ), Finset.sum_eq_single ℓ]
  · simp [(hp_prime ℓ).2.symm]
  · exact fun _ _ hb ↦ ite_eq_right fun hbp ↦ hb (hp_inj hbp)
  · exact fun hmem ↦ absurd (Finset.mem_univ ℓ) hmem

/-- Cardinality of the index type parameterizing conjugacy orbits of meet-irreducible non-rotation
subgroups of `DihedralGroup n`. -/
theorem dihedralNonRotIndex_card {n : ℕ} :
    Nat.card ((p : ↑n.primeFactors) × Fin (n.factorization p.1) ×
        Fin (if p.1 = 2 then 2 else 1)) =
      2 * n.factorization 2 + ∑ p ∈ n.primeFactors.erase 2, n.factorization p := by
  classical
  rw [Nat.card_sigma]; simp only [Nat.card_prod, Nat.card_fin]
  rw [Finset.sum_coe_sort n.primeFactors (fun p ↦ n.factorization p * if p = 2 then 2 else 1)]
  by_cases h2 : 2 ∈ n.primeFactors
  · rw [← Finset.add_sum_erase n.primeFactors _ h2]
    simp only [↓reduceIte, mul_comm (n.factorization 2) 2]
    congr 1; exact Finset.sum_congr rfl fun p hp ↦ by simp [(Finset.mem_erase.mp hp).1]
  · have hfac2 : n.factorization 2 = 0 := by
      rwa [← Nat.support_factorization, Finsupp.notMem_support_iff] at h2
    rw [Finset.erase_eq_of_notMem h2, hfac2, mul_zero, zero_add]
    exact Finset.sum_congr rfl fun p hp ↦ by simp [show p ≠ 2 from fun h ↦ h2 (h ▸ hp)]

/-! ### 2. Dihedral Subgroup Lattice Meets, Conjugation, and Losslessness -/

private lemma dihedralSubgroup_self {n : ℕ} (hn : 0 < n) (j : ZMod n) :
    dihedralSubgroup n n j = ⊤ := by
  refine eq_top_iff.mpr fun g _ ↦ ?_
  have h1 : r (1 : ZMod n) ∈ dihedralSubgroup n n j := by
    have hr := r_div_mem_dihedralSubgroup n n j; rwa [Nat.div_self hn, Nat.cast_one] at hr
  rcases g with i | k
  · exact (by rw [r_one_zpow, ZMod.intCast_zmod_cast] :
      (r 1 : DihedralGroup n) ^ (ZMod.cast i : ℤ) = r i) ▸ zpow_mem h1 _
  · exact (by rw [r_one_zpow, ZMod.intCast_zmod_cast, sr_mul_r, add_sub_cancel] :
      sr j * (r 1 : DihedralGroup n) ^ (ZMod.cast (k - j) : ℤ) = sr k) ▸
      mul_mem (sr_mem_dihedralSubgroup n n j) (zpow_mem h1 _)

/-- For `0 < n` and `d₁, d₂ ∣ n`, `zpowers (r (n / d₁)) ≤ zpowers (r (n / d₂))` iff `d₁ ∣ d₂`. -/
theorem zpowers_r_div_le_iff {n d₁ d₂ : ℕ} (hn : 0 < n) (hd₁ : d₁ ∣ n) (hd₂ : d₂ ∣ n) :
    Subgroup.zpowers (r ((n / d₁ : ℕ) : ZMod n)) ≤ Subgroup.zpowers (r ((n / d₂ : ℕ) : ZMod n)) ↔
      d₁ ∣ d₂ := by
  have : NeZero n := ⟨hn.ne'⟩
  simpa only [r_one_pow] using zpowers_pow_div_le_iff orderOf_r_one hn hd₁ hd₂

/-- For `0 < n` and `d₁, d₂ ∣ n`, `dihedralSubgroup n d₁ j₁ ≤ dihedralSubgroup n d₂ j₂` iff
`d₁ ∣ d₂` and `j₁ ≡ j₂ (mod n / d₂)`. -/
theorem dihedralSubgroup_le_iff {n d₁ d₂ : ℕ} (hn : 0 < n) (hd₁ : d₁ ∣ n) (hd₂ : d₂ ∣ n)
    (j₁ j₂ : ZMod n) : dihedralSubgroup n d₁ j₁ ≤ dihedralSubgroup n d₂ j₂ ↔
      d₁ ∣ d₂ ∧ (j₁.cast : ZMod (n / d₂)) = (j₂.cast : ZMod (n / d₂)) := by
  refine ⟨fun hle ↦ ⟨?_, ?_⟩, ?_⟩
  · have hinf := inf_le_inf_right (TauCeti.dihedralRotations n) hle
    rwa [dihedralSubgroup_inf_rotations hn hd₁, dihedralSubgroup_inf_rotations hn hd₂,
      zpowers_r_div_le_iff hn hd₁ hd₂] at hinf
  · have hsr := hle (sr_mem_dihedralSubgroup n d₁ j₁)
    rwa [mem_dihedralSubgroup_sr_iff hn hd₂, ZMod.castHom_apply, ZMod.castHom_apply] at hsr
  · rintro ⟨h12, hj⟩; rw [dihedralSubgroup_def, Subgroup.closure_le]; rintro g (rfl | rfl)
    · have hle := (zpowers_r_div_le_iff hn hd₁ hd₂).mpr h12
      rw [← dihedralSubgroup_inf_rotations hn hd₂ j₂] at hle; exact (hle (Subgroup.mem_zpowers _)).1
    · change sr j₁ ∈ dihedralSubgroup n d₂ j₂
      rw [mem_dihedralSubgroup_sr_iff hn hd₂, ZMod.castHom_apply, ZMod.castHom_apply]; exact hj

/-- Meet of two rotation subgroups (`0 < n`, `d₁, d₂ ∣ n`) in `DihedralGroup n`. -/
theorem zpowers_r_div_inf {n d₁ d₂ : ℕ} (hn : 0 < n) (hd₁ : d₁ ∣ n) (hd₂ : d₂ ∣ n) :
    Subgroup.zpowers (r ((n / d₁ : ℕ) : ZMod n)) ⊓ Subgroup.zpowers (r ((n / d₂ : ℕ) : ZMod n)) =
      Subgroup.zpowers (r ((n / Nat.gcd d₁ d₂ : ℕ) : ZMod n)) := by
  have hg : Nat.gcd d₁ d₂ ∣ n := (Nat.gcd_dvd_left d₁ d₂).trans hd₁
  refine le_antisymm ?_ (le_inf ((zpowers_r_div_le_iff hn hg hd₁).mpr (Nat.gcd_dvd_left _ _))
    ((zpowers_r_div_le_iff hn hg hd₂).mpr (Nat.gcd_dvd_right _ _)))
  have hle_rot : Subgroup.zpowers (r ((n / d₁ : ℕ) : ZMod n)) ⊓
      Subgroup.zpowers (r ((n / d₂ : ℕ) : ZMod n)) ≤ TauCeti.dihedralRotations n :=
    inf_le_left.trans (Subgroup.zpowers_le.mpr (TauCeti.r_mem_dihedralRotations _))
  have hrot := subgroup_eq_zpowers_r_of_le_rotations hn hle_rot
  rw [hrot.2, zpowers_r_div_le_iff hn hrot.1 hg]
  exact Nat.dvd_gcd ((zpowers_r_div_le_iff hn hrot.1 hd₁).mp (hrot.2 ▸ inf_le_left))
    ((zpowers_r_div_le_iff hn hrot.1 hd₂).mp (hrot.2 ▸ inf_le_right))

/-- Two dihedral subgroups (`0 < n`, `d₁, d₂ ∣ n`) sharing `sr j` meet in
`dihedralSubgroup n (Nat.gcd d₁ d₂) j`. -/
theorem dihedralSubgroup_inf_same {n d₁ d₂ : ℕ} (hn : 0 < n) (hd₁ : d₁ ∣ n) (hd₂ : d₂ ∣ n)
    (j : ZMod n) :
    dihedralSubgroup n d₁ j ⊓ dihedralSubgroup n d₂ j = dihedralSubgroup n (Nat.gcd d₁ d₂) j := by
  have hg : Nat.gcd d₁ d₂ ∣ n := (Nat.gcd_dvd_left d₁ d₂).trans hd₁
  refine le_antisymm ?_ (le_inf
    ((dihedralSubgroup_le_iff hn hg hd₁ j j).mpr ⟨Nat.gcd_dvd_left _ _, rfl⟩)
    ((dihedralSubgroup_le_iff hn hg hd₂ j j).mpr ⟨Nat.gcd_dvd_right _ _, rfl⟩))
  have hrot : ∀ i : ZMod n, r i ∈ dihedralSubgroup n d₁ j ⊓ dihedralSubgroup n d₂ j →
      r i ∈ dihedralSubgroup n (Nat.gcd d₁ d₂) j := fun i ⟨h1, h2⟩ ↦ by
    have hinf : r i ∈ Subgroup.zpowers (r ((n / d₁ : ℕ) : ZMod n)) ⊓
        Subgroup.zpowers (r ((n / d₂ : ℕ) : ZMod n)) := by
      rw [← dihedralSubgroup_inf_rotations hn hd₁ j, ← dihedralSubgroup_inf_rotations hn hd₂ j]
      exact ⟨⟨h1, TauCeti.r_mem_dihedralRotations i⟩, ⟨h2, TauCeti.r_mem_dihedralRotations i⟩⟩
    rw [zpowers_r_div_inf hn hd₁ hd₂] at hinf
    exact (dihedralSubgroup_inf_rotations hn hg j ▸ hinf).1
  rintro (i | k) hx
  · exact hrot i hx
  · have hsrj : sr j ∈ dihedralSubgroup n d₁ j ⊓ dihedralSubgroup n d₂ j :=
      ⟨sr_mem_dihedralSubgroup n d₁ j, sr_mem_dihedralSubgroup n d₂ j⟩
    exact (by rw [sr_mul_r, add_sub_cancel] : sr j * r (k - j) = sr k) ▸
      mul_mem (sr_mem_dihedralSubgroup n (Nat.gcd d₁ d₂) j)
        (hrot (k - j) ((sr_mul_sr j k) ▸ mul_mem hsrj hx))

/-- Meet of `dihedralSubgroup n d₁ j` and `zpowers (r (n / d₂))` (`0 < n`, `d₁, d₂ ∣ n`). -/
theorem dihedralSubgroup_inf_zpowers_r_div {n d₁ d₂ : ℕ} (hn : 0 < n) (hd₁ : d₁ ∣ n)
    (hd₂ : d₂ ∣ n) (j : ZMod n) :
    dihedralSubgroup n d₁ j ⊓ Subgroup.zpowers (r ((n / d₂ : ℕ) : ZMod n)) =
      Subgroup.zpowers (r ((n / Nat.gcd d₁ d₂ : ℕ) : ZMod n)) := by
  rw [← inf_eq_right.mpr (Subgroup.zpowers_le.mpr (TauCeti.r_mem_dihedralRotations _)),
    ← inf_assoc, dihedralSubgroup_inf_rotations hn hd₁ j, zpowers_r_div_inf hn hd₁ hd₂]

private lemma dihedralSubgroup_eq_of_sr_mem {n d : ℕ} (hn : 0 < n) (hd : d ∣ n) {j k : ZMod n}
    (hk : sr k ∈ dihedralSubgroup n d j) : dihedralSubgroup n d j = dihedralSubgroup n d k := by
  rw [mem_dihedralSubgroup_sr_iff hn hd, ZMod.castHom_apply, ZMod.castHom_apply] at hk
  exact le_antisymm ((dihedralSubgroup_le_iff hn hd hd j k).mpr ⟨dvd_refl d, hk.symm⟩)
    ((dihedralSubgroup_le_iff hn hd hd k j).mpr ⟨dvd_refl d, hk⟩)

/-- If two dihedral subgroups (`0 < n`, `d₁, d₂ ∣ n`) share `sr k`, their meet is
`dihedralSubgroup n (Nat.gcd d₁ d₂) k`. -/
theorem dihedralSubgroup_inf_eq_of_sr_mem {n d₁ d₂ : ℕ} (hn : 0 < n) (hd₁ : d₁ ∣ n)
    (hd₂ : d₂ ∣ n) {j₁ j₂ k : ZMod n}
    (hk : sr k ∈ dihedralSubgroup n d₁ j₁ ⊓ dihedralSubgroup n d₂ j₂) :
    dihedralSubgroup n d₁ j₁ ⊓ dihedralSubgroup n d₂ j₂ =
      dihedralSubgroup n (Nat.gcd d₁ d₂) k := by
  rw [dihedralSubgroup_eq_of_sr_mem hn hd₁ hk.1, dihedralSubgroup_eq_of_sr_mem hn hd₂ hk.2]
  exact dihedralSubgroup_inf_same hn hd₁ hd₂ k

/-- If two dihedral subgroups (`0 < n`, `d₁, d₂ ∣ n`) share no reflection, their meet is
`zpowers (r (n / Nat.gcd d₁ d₂))`. -/
theorem dihedralSubgroup_inf_eq_zpowers_of_not_sr_mem {n d₁ d₂ : ℕ} (hn : 0 < n) (hd₁ : d₁ ∣ n)
    (hd₂ : d₂ ∣ n) {j₁ j₂ : ZMod n}
    (hno : ∀ k : ZMod n, sr k ∉ dihedralSubgroup n d₁ j₁ ⊓ dihedralSubgroup n d₂ j₂) :
    dihedralSubgroup n d₁ j₁ ⊓ dihedralSubgroup n d₂ j₂ =
      Subgroup.zpowers (r ((n / Nat.gcd d₁ d₂ : ℕ) : ZMod n)) := by
  have hle : dihedralSubgroup n d₁ j₁ ⊓ dihedralSubgroup n d₂ j₂ ≤ TauCeti.dihedralRotations n
    | r i, _ => TauCeti.r_mem_dihedralRotations i
    | sr k, hg => absurd hg (hno k)
  calc dihedralSubgroup n d₁ j₁ ⊓ dihedralSubgroup n d₂ j₂
      = (dihedralSubgroup n d₁ j₁ ⊓ dihedralSubgroup n d₂ j₂) ⊓ TauCeti.dihedralRotations n :=
        (inf_eq_left.mpr hle).symm
    _ = (dihedralSubgroup n d₁ j₁ ⊓ TauCeti.dihedralRotations n) ⊓
        (dihedralSubgroup n d₂ j₂ ⊓ TauCeti.dihedralRotations n) := by ac_rfl
    _ = _ := by rw [dihedralSubgroup_inf_rotations hn hd₁, dihedralSubgroup_inf_rotations hn hd₂,
                  zpowers_r_div_inf hn hd₁ hd₂]

/-- Conjugating `dihedralSubgroup n d j` by `r a` yields `dihedralSubgroup n d (j - 2 * a)`. -/
@[scoped simp]
theorem conjAct_r_smul_dihedralSubgroup {n d : ℕ} (a j : ZMod n) :
    ConjAct.toConjAct (r a) • dihedralSubgroup n d j = dihedralSubgroup n d (j - 2 * a) := by
  rw [dihedralSubgroup_def, dihedralSubgroup_def, Subgroup.smul_closure, Set.smul_set_insert,
    Set.smul_set_singleton, show ConjAct.toConjAct (r a) • r ((n / d : ℕ) : ZMod n) =
      r ((n / d : ℕ) : ZMod n) by rw [ConjAct.toConjAct_smul, inv_r, r_mul_r, r_mul_r,
      add_neg_cancel_comm], show ConjAct.toConjAct (r a) • sr j = sr (j - 2 * a) by
      rw [ConjAct.toConjAct_smul, inv_r, r_mul_sr, sr_mul_r]; congr 1; ring]

/-- Conjugating `dihedralSubgroup n d j` by `sr a` yields `dihedralSubgroup n d (2 * a - j)`. -/
@[scoped simp]
theorem conjAct_sr_smul_dihedralSubgroup {n d : ℕ} (a j : ZMod n) :
    ConjAct.toConjAct (sr a) • dihedralSubgroup n d j = dihedralSubgroup n d (2 * a - j) := by
  have hc : ConjAct.toConjAct (sr a) • r ((n / d : ℕ) : ZMod n) =
      (r ((n / d : ℕ) : ZMod n))⁻¹ := by
    rw [ConjAct.toConjAct_smul, inv_sr, sr_mul_r, sr_mul_sr, inv_r]; congr 1; ring
  have hs : ConjAct.toConjAct (sr a) • sr j = sr (2 * a - j) := by
    rw [ConjAct.toConjAct_smul, inv_sr, sr_mul_sr, r_mul_sr]; congr 1; ring
  rw [dihedralSubgroup_def, dihedralSubgroup_def, Subgroup.smul_closure, Set.smul_set_insert,
    Set.smul_set_singleton, hc, hs]
  refine le_antisymm ?_ ?_ <;> rw [Subgroup.closure_le] <;> rintro _ (rfl | rfl)
  · exact inv_mem (Subgroup.subset_closure (by simp))
  · exact Subgroup.subset_closure (by simp)
  · exact inv_inv (r ((n / d : ℕ) : ZMod n)) ▸ inv_mem (Subgroup.subset_closure (by simp))
  · exact Subgroup.subset_closure (by simp)

/-- If a non-rotation subgroup `K ≤ DihedralGroup n` (`0 < n`) satisfies `K ≤ H` and
`ConjAct.toConjAct g • K ≤ H`, then `g` normalizes `H`. -/
theorem normalizer_dihedral_of_not_le_rotations {n : ℕ} (hn : 0 < n)
    ⦃K H : Subgroup (DihedralGroup n)⦄ (g : DihedralGroup n)
    (hK : ¬ K ≤ TauCeti.dihedralRotations n) (hKH : K ≤ H) (hg : ConjAct.toConjAct g • K ≤ H) :
    g ∈ Subgroup.normalizer (H : Set (DihedralGroup n)) := by
  obtain ⟨j, hjK⟩ : ∃ j : ZMod n, sr j ∈ K := by
    by_contra hno; push Not at hno; refine hK fun x hx ↦ ?_
    rcases x with i | j; exacts [TauCeti.r_mem_dihedralRotations i, absurd hx (hno j)]
  let hspec := subgroup_closure_r_sr hn fun hle ↦ hK (hKH.trans hle)
  set s := Nat.card ↥(H ⊓ TauCeti.dihedralRotations n)
  obtain ⟨j', -, hHeq⟩ := hspec.2; rw [← dihedralSubgroup_def] at hHeq
  have hH_j : H = dihedralSubgroup n s j :=
    hHeq.trans (dihedralSubgroup_eq_of_sr_mem hn hspec.1 (hHeq ▸ hKH hjK))
  have hgjH : g * sr j * g⁻¹ ∈ dihedralSubgroup n s j := hH_j ▸ hg ⟨sr j, hjK, rfl⟩
  rw [hH_j, ← Subgroup.conjAct_pointwise_smul_iff]; rcases g with a | a
  · rw [conjAct_r_smul_dihedralSubgroup]
    rw [show r a * sr j * (r a)⁻¹ = sr (j - 2 * a) by
      rw [inv_r, r_mul_sr, sr_mul_r]; congr 1; ring] at hgjH
    exact (dihedralSubgroup_eq_of_sr_mem hn hspec.1 hgjH).symm
  · rw [conjAct_sr_smul_dihedralSubgroup]
    rw [show sr a * sr j * (sr a)⁻¹ = sr (2 * a - j) by
      rw [inv_sr, sr_mul_sr, r_mul_sr]; congr 1; ring] at hgjH
    exact (dihedralSubgroup_eq_of_sr_mem hn hspec.1 hgjH).symm

/-- Normalizer conjugation witness for `K ≤ H` and `ConjAct.toConjAct g • K ≤ H` in
`DihedralGroup n` (`0 < n`). -/
theorem exists_normalizer_conj_eq_dihedralGroup {n : ℕ} (hn : 0 < n)
    ⦃K H : Subgroup (DihedralGroup n)⦄ (g : DihedralGroup n)
    (hKH : K ≤ H) (hg : ConjAct.toConjAct g • K ≤ H) :
    ∃ h ∈ Subgroup.normalizer (H : Set (DihedralGroup n)),
      ConjAct.toConjAct h • K = ConjAct.toConjAct g • K := by
  by_cases hK : K ≤ TauCeti.dihedralRotations n
  · refine ⟨1, (Subgroup.normalizer (H : Set (DihedralGroup n))).one_mem, ?_⟩
    rw [ConjAct.toConjAct_one, one_smul, (normal_of_le_rotations hK).conjAct]
  · exact ⟨g, normalizer_dihedral_of_not_le_rotations hn g hK hKH hg, rfl⟩

/-- Every finite dihedral group `DihedralGroup n` (`0 < n`) is lossless. -/
theorem isLossless_dihedralGroup {n : ℕ} (hn : 0 < n) : IsLossless (DihedralGroup n) := by
  rw [isLossless_iff]; exact exists_normalizer_conj_eq_dihedralGroup hn

/-! ### 3. Meet-Irreducible Classification and Conjugacy Orbits -/

/-- The rotation subgroup `TauCeti.dihedralRotations n` is meet-irreducible in `DihedralGroup n`. -/
theorem infIrred_dihedralRotations (n : ℕ) : InfIrred (TauCeti.dihedralRotations n) := by
  refine infIrred_of_lt_of_forall_gt_le (lt_top_iff_ne_top.mpr fun htop ↦
    TauCeti.sr_notMem_dihedralRotations 0 (htop ▸ Subgroup.mem_top (sr 0))) fun M hM ↦ ?_
  obtain ⟨g, hgM, hgR⟩ :=
    IsConcreteLE.not_le_iff_exists.mp (fun hle : M ≤ TauCeti.dihedralRotations n ↦ hM.not_ge hle)
  obtain ⟨j, rfl⟩ : ∃ j : ZMod n, g = sr j := by
    rcases g with i | j; exacts [absurd (TauCeti.r_mem_dihedralRotations i) hgR, ⟨j, rfl⟩]
  refine top_le_iff.mpr (eq_top_iff.mpr fun x _ ↦ ?_); rcases x with i | k
  · exact hM.le (TauCeti.r_mem_dihedralRotations i)
  · exact (by rw [sr_mul_r, add_sub_cancel] : sr j * r (k - j) = sr k) ▸
      mul_mem hgM (hM.le (TauCeti.r_mem_dihedralRotations (k - j)))

/-- For `0 < n`, `K ≤ TauCeti.dihedralRotations n` is meet-irreducible iff
`K = TauCeti.dihedralRotations n`. -/
theorem infIrred_iff_eq_rotations_of_le_dihedralRotations {n : ℕ} (hn : 0 < n)
    {K : Subgroup (DihedralGroup n)} (hK : K ≤ TauCeti.dihedralRotations n) :
    InfIrred K ↔ K = TauCeti.dihedralRotations n := by
  refine ⟨fun hinf ↦ ?_, fun hEq ↦ hEq ▸ infIrred_dihedralRotations n⟩
  have hrot := subgroup_eq_zpowers_r_of_le_rotations hn hK
  rcases hinf.2 (by rw [dihedralSubgroup_inf_rotations hn hrot.1 0, ← hrot.2] :
      dihedralSubgroup n (Nat.card K) 0 ⊓ TauCeti.dihedralRotations n = K) with hD | hR
  · exact absurd (hD.symm ▸ hK) (dihedralSubgroup_not_le_rotations n (Nat.card K) 0)
  · exact hR.symm

/-- For `0 < n` and `t ∣ n`, `dihedralSubgroup n t j` satisfies `InfIrred` iff
`IsPrimePow (n / t)`. -/
theorem infIrred_dihedralSubgroup_iff {n t : ℕ} (hn : 0 < n) (ht : t ∣ n) (j : ZMod n) :
    InfIrred (dihedralSubgroup n t j) ↔ IsPrimePow (n / t) := by
  have ht_pos : 0 < t := Nat.pos_of_dvd_of_pos ht hn
  constructor
  · intro hinf; by_contra hnot
    have hne : t ≠ n := fun htn ↦ by
      subst htn; rw [dihedralSubgroup_self hn j] at hinf; exact not_infIrred_top hinf
    have ht_lt : t < n := lt_of_le_of_ne (Nat.le_of_dvd hn ht) hne
    have hq_gt : 1 < n / t := (Nat.lt_div_iff_mul_lt' ht 1).mpr (by simpa using ht_lt)
    set q := n / t; set p := q.minFac; have hp : p.Prime := Nat.minFac_prime hq_gt.ne'
    set v := q.factorization p
    have hv_pos : 0 < v := hp.factorization_pos_of_dvd (by omega) (Nat.minFac_dvd q)
    set u := ordCompl[p] q; have hqu : p ^ v * u = q := Nat.ordProj_mul_ordCompl_eq_self q p
    have hu_gt : 1 < u := Nat.one_lt_iff_ne_zero_and_ne_one.mpr
      ⟨(Nat.ordCompl_pos p (by omega)).ne',
        fun hu1 ↦ hnot (by rw [← hqu, hu1, mul_one]; exact hp.isPrimePow.pow hv_pos.ne')⟩
    have hcop : Nat.Coprime (p ^ v) u := (Nat.coprime_ordCompl hp (by omega)).pow_left v
    have htpv : t * p ^ v ∣ n := ⟨u, by rw [mul_assoc, hqu, Nat.mul_div_cancel' ht]⟩
    have htu : t * u ∣ n :=
      ⟨p ^ v, by rw [mul_assoc, mul_comm u (p ^ v), hqu, Nat.mul_div_cancel' ht]⟩
    rcases hinf.2 (by rw [dihedralSubgroup_inf_same hn htpv htu j, Nat.gcd_mul_left,
        hcop.gcd_eq_one, mul_one] :
        dihedralSubgroup n (t * p ^ v) j ⊓ dihedralSubgroup n (t * u) j =
          dihedralSubgroup n t j) with h1 | h2
    · have := Nat.le_of_dvd ht_pos ((dihedralSubgroup_le_iff hn htpv ht j j).mp h1.le).1
      have := one_lt_pow₀ hp.one_lt hv_pos.ne'; nlinarith
    · have := Nat.le_of_dvd ht_pos ((dihedralSubgroup_le_iff hn htu ht j j).mp h2.le).1; nlinarith
  · intro hpp; obtain ⟨p, m, hp, hm, hpm⟩ := (isPrimePow_nat_iff _).mp hpp
    have htp : t * p ∣ n := ⟨p ^ (m - 1), by
      rw [mul_assoc, ← pow_succ', Nat.sub_add_cancel hm, hpm, Nat.mul_div_cancel' ht]⟩
    have hlt : dihedralSubgroup n t j < dihedralSubgroup n (t * p) j := by
      refine lt_of_le_of_ne ((dihedralSubgroup_le_iff hn ht htp j j).mpr ⟨dvd_mul_right t p, rfl⟩)
        fun heq ↦ ?_
      have := Nat.le_of_dvd ht_pos ((dihedralSubgroup_le_iff hn htp ht j j).mp heq.ge).1
      have := hp.one_lt; nlinarith
    refine infIrred_of_lt_of_forall_gt_le hlt fun M hM ↦ ?_
    let hspec := subgroup_closure_r_sr hn fun hle ↦
      dihedralSubgroup_not_le_rotations n t j (hM.le.trans hle)
    set s := Nat.card ↥(M ⊓ TauCeti.dihedralRotations n); have hs : s ∣ n := hspec.1
    obtain ⟨j', -, hMeq⟩ := hspec.2; rw [← dihedralSubgroup_def] at hMeq
    have hM_j : M = dihedralSubgroup n s j :=
      hMeq.trans (dihedralSubgroup_eq_of_sr_mem hn hs
        (hMeq ▸ hM.le (sr_mem_dihedralSubgroup n t j)))
    have hts : t ∣ s := ((dihedralSubgroup_le_iff hn ht hs j j).mp (hM_j ▸ hM.le)).1
    have ht_lt_s : t < s := lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos hs hn) hts)
      fun heq ↦ hM.ne (by rw [hM_j, heq])
    have hst_gt : 1 < s / t := (Nat.lt_div_iff_mul_lt' hts 1).mpr (by simpa using ht_lt_s)
    obtain ⟨k, -, hk_eq⟩ := (Nat.dvd_prime_pow hp).mp ((Nat.mul_dvd_mul_iff_left ht_pos).mp
      (by rw [Nat.mul_div_cancel' hts, hpm, Nat.mul_div_cancel' ht]; exact hs))
    have hk_pos : 1 ≤ k := by by_contra h0; rw [show k = 0 by omega, pow_zero] at hk_eq; omega
    have htp_s : t * p ∣ s := by
      rw [← Nat.mul_div_cancel' hts]; exact mul_dvd_mul_left t (hk_eq ▸ dvd_pow_self p (by omega))
    exact hM_j ▸ (dihedralSubgroup_le_iff hn htp hs j j).mpr ⟨htp_s, rfl⟩

/-- For `0 < n` and `t ∣ n`, `dihedralSubgroup n t j` is meet-irreducible iff
`IsPrimePow (n / t)`. -/
theorem isMeetIrreducible_dihedralSubgroup_iff {n t : ℕ} (hn : 0 < n) (ht : t ∣ n) (j : ZMod n) :
    IsMeetIrreducible (dihedralSubgroup n t j) ↔ IsPrimePow (n / t) := by
  rw [isMeetIrreducible_iff_infIrred]; exact infIrred_dihedralSubgroup_iff hn ht j

/-- When `0 < n`, `t ∣ n`, and `Odd (n / t)`, all `dihedralSubgroup n t j` lie in one orbit. -/
theorem mem_orbit_dihedralSubgroup_of_odd {n t : ℕ} (hn : 0 < n) (ht : t ∣ n)
    (hodd : Odd (n / t)) (j₁ j₂ : ZMod n) :
    dihedralSubgroup n t j₁ ∈ MulAction.orbit (ConjAct (DihedralGroup n))
      (dihedralSubgroup n t j₂) := by
  obtain ⟨k, hk⟩ := hodd; let a : ZMod n := ((k + 1 : ℕ) : ZMod n) * (j₂ - j₁)
  refine MulAction.mem_orbit_iff.mpr ⟨ConjAct.toConjAct (r a), ?_⟩
  rw [conjAct_r_smul_dihedralSubgroup]
  have hj : ((j₂ - 2 * a).cast : ZMod (n / t)) = (j₁.cast : ZMod (n / t)) := by
    have hdiv : n / t ∣ n := Nat.div_dvd_of_dvd ht
    have hcmul : ∀ x y : ZMod n, ((x * y).cast : ZMod (n / t)) =
        (x.cast : ZMod (n / t)) * (y.cast : ZMod (n / t)) :=
      fun x y ↦ (ZMod.castHom hdiv (ZMod (n / t))).map_mul x y
    have htwo : ((2 * (k + 1) : ℕ) : ZMod (n / t)) = 1 := by
      rw [show 2 * (k + 1) = (n / t) + 1 by omega, Nat.cast_add, ZMod.natCast_self, zero_add,
        Nat.cast_one]
    rw [ZMod.cast_sub hdiv, hcmul, hcmul, show ((2 : ZMod n).cast : ZMod (n / t)) = 2 by
        rw [← Nat.cast_ofNat (R := ZMod n), ZMod.cast_natCast hdiv, Nat.cast_ofNat],
      ZMod.cast_natCast hdiv (k + 1), ← mul_assoc,
      show (2 : ZMod (n / t)) * ((k + 1 : ℕ) : ZMod (n / t)) =
        ((2 * (k + 1) : ℕ) : ZMod (n / t)) by push_cast; ring,
      htwo, one_mul, ZMod.cast_sub hdiv, sub_sub_cancel]
  exact le_antisymm ((dihedralSubgroup_le_iff hn ht ht _ _).mpr ⟨dvd_refl t, hj⟩)
    ((dihedralSubgroup_le_iff hn ht ht _ _).mpr ⟨dvd_refl t, hj.symm⟩)

/-- When `0 < n`, `t ∣ n`, and `Even (n / t)`, `dihedralSubgroup n t j₁` and
`dihedralSubgroup n t j₂` are conjugate iff `j₁ ≡ j₂ (mod 2)`. -/
theorem mem_orbit_dihedralSubgroup_iff_of_even {n t : ℕ} (hn : 0 < n) (ht : t ∣ n)
    (heven : Even (n / t)) (j₁ j₂ : ZMod n) :
    dihedralSubgroup n t j₁ ∈ MulAction.orbit (ConjAct (DihedralGroup n))
        (dihedralSubgroup n t j₂) ↔ (j₁.cast : ZMod 2) = (j₂.cast : ZMod 2) := by
  have : NeZero n := ⟨hn.ne'⟩
  have h2q : 2 ∣ n / t := even_iff_two_dvd.mp heven
  have hqn : n / t ∣ n := Nat.div_dvd_of_dvd ht; have h2n : 2 ∣ n := h2q.trans hqn
  have hc2 : ((2 : ZMod n).cast : ZMod 2) = 0 := by
    rw [← Nat.cast_ofNat (R := ZMod n), ZMod.cast_natCast h2n]; rfl
  have hcast_trans : ∀ x : ZMod n, ((x.cast : ZMod (n / t)).cast : ZMod 2) = (x.cast : ZMod 2) :=
    fun x ↦ by
      conv_lhs => rw [← ZMod.natCast_zmod_val x, ZMod.cast_natCast hqn, ZMod.cast_natCast h2q]
      conv_rhs => rw [← ZMod.natCast_zmod_val x, ZMod.cast_natCast h2n]
  have hcmul2 : ∀ x y : ZMod n, ((x * y).cast : ZMod 2) = (x.cast : ZMod 2) * (y.cast : ZMod 2) :=
    fun x y ↦ (ZMod.castHom h2n (ZMod 2)).map_mul x y
  refine ⟨?_, fun hj ↦ ?_⟩
  · rw [MulAction.mem_orbit_iff]; rintro ⟨g, hg⟩
    induction g using ConjAct.rec with | h g =>
    rcases g with a | a
    · rw [conjAct_r_smul_dihedralSubgroup] at hg
      have hmod2 := congrArg (fun z : ZMod (n / t) ↦ (z.cast : ZMod 2))
        ((dihedralSubgroup_le_iff hn ht ht _ _).mp hg.le).2
      rw [hcast_trans, hcast_trans, ZMod.cast_sub h2n, hcmul2, hc2, zero_mul, sub_zero] at hmod2
      exact hmod2.symm
    · rw [conjAct_sr_smul_dihedralSubgroup] at hg
      have hmod2 := congrArg (fun z : ZMod (n / t) ↦ (z.cast : ZMod 2))
        ((dihedralSubgroup_le_iff hn ht ht _ _).mp hg.le).2
      rw [hcast_trans, hcast_trans, ZMod.cast_sub h2n, hcmul2, hc2, zero_mul, zero_sub,
        ZMod.neg_eq_self_mod_two] at hmod2
      exact hmod2.symm
  · have h2_dvd_val : 2 ∣ (j₂ - j₁).val := by
      have hdiff : ((j₂ - j₁).cast : ZMod 2) = 0 := by rw [ZMod.cast_sub h2n, hj, sub_self]
      rwa [← ZMod.natCast_zmod_val (j₂ - j₁), ZMod.cast_natCast h2n,
        ZMod.natCast_eq_zero_iff] at hdiff
    let a : ZMod n := (((j₂ - j₁).val / 2 : ℕ) : ZMod n)
    have h2a : 2 * a = j₂ - j₁ := by
      change (2 : ZMod n) * (((j₂ - j₁).val / 2 : ℕ) : ZMod n) = j₂ - j₁
      rw [← Nat.cast_ofNat, ← Nat.cast_mul, Nat.mul_div_cancel' h2_dvd_val, ZMod.natCast_zmod_val]
    exact MulAction.mem_orbit_iff.mpr
      ⟨ConjAct.toConjAct (r a), by rw [conjAct_r_smul_dihedralSubgroup, h2a, sub_sub_cancel]⟩

/-- When `0 < n`, `t ∣ n`, and `Even (n / t)`, `dihedralSubgroup n t 0` and
`dihedralSubgroup n t 1` lie in distinct conjugacy orbits. -/
theorem orbit_dihedralSubgroup_zero_ne_one_of_even {n t : ℕ} (hn : 0 < n) (ht : t ∣ n)
    (heven : Even (n / t)) :
    MulAction.orbit (ConjAct (DihedralGroup n)) (dihedralSubgroup n t 0) ≠
      MulAction.orbit (ConjAct (DihedralGroup n)) (dihedralSubgroup n t 1) := fun h ↦ by
  have hmem := h ▸ MulAction.mem_orbit_self (dihedralSubgroup n t 0)
  rw [mem_orbit_dihedralSubgroup_iff_of_even hn ht heven, ZMod.cast_zero,
    ZMod.cast_one ((even_iff_two_dvd.mp heven).trans (Nat.div_dvd_of_dvd ht))] at hmem
  exact zero_ne_one hmem

/-! ### 4. Transversal, Transfer Width of `DihedralGroup n`, and Minimal Generating Set -/

/-- Transversal of conjugacy classes of meet-irreducible non-rotation subgroups of
`DihedralGroup n`. -/
noncomputable def dihedralNonRotRep (n : ℕ)
    (x : (p : ↑n.primeFactors) × Fin (n.factorization p.1) × Fin (if p.1 = 2 then 2 else 1)) :
    Subgroup (DihedralGroup n) :=
  dihedralSubgroup n (n / x.1.1 ^ (x.2.1.1 + 1)) (x.2.2.1 : ZMod n)

/-- Definitional equation for `dihedralNonRotRep`. -/
theorem dihedralNonRotRep_def (n : ℕ)
    (x : (p : ↑n.primeFactors) × Fin (n.factorization p.1) × Fin (if p.1 = 2 then 2 else 1)) :
    dihedralNonRotRep n x = dihedralSubgroup n (n / x.1.1 ^ (x.2.1.1 + 1)) (x.2.2.1 : ZMod n) :=
  rfl

/-- Divisibility of the rotation-part order `n / p ^ (r + 1)` in `dihedralNonRotRep`. -/
theorem dihedralNonRotRep_dvd {n : ℕ}
    (x : (p : ↑n.primeFactors) × Fin (n.factorization p.1) × Fin (if p.1 = 2 then 2 else 1)) :
    n / x.1.1 ^ (x.2.1.1 + 1) ∣ n :=
  Nat.div_dvd_of_dvd ((Nat.pow_dvd_pow x.1.1 x.2.1.2).trans (Nat.ordProj_dvd n x.1.1))

/-- Every `dihedralNonRotRep n x` (`0 < n`) is meet-irreducible and non-rotation. -/
theorem dihedralNonRotRep_mem {n : ℕ} (hn : 0 < n)
    (x : (p : ↑n.primeFactors) × Fin (n.factorization p.1) × Fin (if p.1 = 2 then 2 else 1)) :
    InfIrred (dihedralNonRotRep n x) ∧ ¬ dihedralNonRotRep n x ≤ TauCeti.dihedralRotations n := by
  rcases x with ⟨⟨p, hp_mem⟩, m, b⟩
  have hp : p.Prime := (Nat.mem_primeFactors.mp hp_mem).1
  have hdiv : n / (n / p ^ (m.1 + 1)) = p ^ (m.1 + 1) :=
    Nat.div_div_self ((Nat.pow_dvd_pow p m.2).trans (Nat.ordProj_dvd n p)) hn.ne'
  refine ⟨?_, dihedralSubgroup_not_le_rotations _ _ _⟩
  rw [dihedralNonRotRep_def, infIrred_dihedralSubgroup_iff hn (dihedralNonRotRep_dvd _), hdiv]
  exact hp.isPrimePow.pow (Nat.succ_ne_zero _)

/-- Every meet-irreducible non-rotation subgroup of `DihedralGroup n` (`0 < n`) is conjugate to
`dihedralNonRotRep n x` for some index `x`. -/
theorem dihedralNonRotRep_surj {n : ℕ} (hn : 0 < n) {H : Subgroup (DihedralGroup n)}
    (hinf : InfIrred H) (hnot : ¬ H ≤ TauCeti.dihedralRotations n) :
    ∃ x, MulAction.orbit (ConjAct (DihedralGroup n)) (dihedralNonRotRep n x) =
      MulAction.orbit (ConjAct (DihedralGroup n)) H := by
  let hspec := subgroup_closure_r_sr hn hnot
  set t := Nat.card ↥(H ⊓ TauCeti.dihedralRotations n); have ht : t ∣ n := hspec.1
  obtain ⟨j, -, hHeq⟩ := hspec.2; rw [← dihedralSubgroup_def] at hHeq
  obtain ⟨p, k, hp, hk, hpk⟩ := (isPrimePow_nat_iff _).mp
    ((infIrred_dihedralSubgroup_iff hn ht j).mp (hHeq ▸ hinf))
  have hpk_dvd : p ^ k ∣ n := hpk ▸ Nat.div_dvd_of_dvd ht
  have hp_mem : p ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, (dvd_pow_self p hk.ne').trans hpk_dvd, hn.ne'⟩
  have hk_le : k ≤ n.factorization p := (hp.pow_dvd_iff_le_factorization hn.ne').mp hpk_dvd
  have ht_eq : t = n / p ^ k := by rw [hpk, Nat.div_div_self ht hn.ne']
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  by_cases hp2 : p = 2
  · subst hp2
    have h2n : 2 ∣ n := (dvd_pow_self 2 (Nat.succ_ne_zero m)).trans hpk_dvd
    have heven : Even (n / t) := even_iff_two_dvd.mpr (hpk ▸ dvd_pow_self 2 (Nat.succ_ne_zero m))
    refine ⟨⟨⟨2, hp_mem⟩, ⟨m, hk_le⟩, ⟨(j.cast : ZMod 2).val, (j.cast : ZMod 2).val_lt⟩⟩, ?_⟩
    rw [dihedralNonRotRep_def, hHeq, MulAction.orbit_eq_iff, ← ht_eq,
      mem_orbit_dihedralSubgroup_iff_of_even hn ht heven]
    change (((j.cast : ZMod 2).val : ℕ) : ZMod n).cast = (j.cast : ZMod 2)
    rw [ZMod.cast_natCast h2n]; exact ZMod.natCast_zmod_val (j.cast : ZMod 2)
  · refine ⟨⟨⟨p, hp_mem⟩, ⟨m, hk_le⟩, ⟨0, by simp [hp2]⟩⟩, ?_⟩
    rw [dihedralNonRotRep_def, hHeq, MulAction.orbit_eq_iff, ← ht_eq]
    exact mem_orbit_dihedralSubgroup_of_odd hn ht (hpk ▸ (hp.odd_of_ne_two hp2).pow) _ j

/-- Distinct indices in `dihedralNonRotRep n` (`0 < n`) yield distinct conjugacy orbits. -/
theorem dihedralNonRotRep_inj {n : ℕ} (hn : 0 < n) :
    Function.Injective (fun x ↦ MulAction.orbit (ConjAct (DihedralGroup n))
      (dihedralNonRotRep n x)) := by
  rintro ⟨⟨p₁, hp₁_mem⟩, m₁, b₁⟩ ⟨⟨p₂, hp₂_mem⟩, m₂, b₂⟩ heq; dsimp only at heq
  obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp (heq ▸ MulAction.mem_orbit_self _)
  have hdvd₁ := dihedralNonRotRep_dvd ⟨⟨p₁, hp₁_mem⟩, m₁, b₁⟩
  have hdvd₂ := dihedralNonRotRep_dvd ⟨⟨p₂, hp₂_mem⟩, m₂, b₂⟩
  have hcard_inf : Nat.card ↥(dihedralNonRotRep n ⟨⟨p₁, hp₁_mem⟩, m₁, b₁⟩ ⊓
      TauCeti.dihedralRotations n) =
      Nat.card ↥(dihedralNonRotRep n ⟨⟨p₂, hp₂_mem⟩, m₂, b₂⟩ ⊓ TauCeti.dihedralRotations n) := by
    have hsmul : g • (dihedralNonRotRep n ⟨⟨p₂, hp₂_mem⟩, m₂, b₂⟩ ⊓ TauCeti.dihedralRotations n) =
        dihedralNonRotRep n ⟨⟨p₁, hp₁_mem⟩, m₁, b₁⟩ ⊓ TauCeti.dihedralRotations n := by
      rw [Subgroup.smul_inf, hg, (TauCeti.dihedralRotations_normal n).conjAct g]
    rw [← hsmul, ← Nat.card_congr (Subgroup.equivSMul g _).toEquiv]
  rw [dihedralNonRotRep_def, dihedralNonRotRep_def, natCard_dihedralSubgroup_inf_rotations hn hdvd₁,
    natCard_dihedralSubgroup_inf_rotations hn hdvd₂] at hcard_inf
  have hdiv₁ : n / (n / p₁ ^ (m₁.1 + 1)) = p₁ ^ (m₁.1 + 1) :=
    Nat.div_div_self ((Nat.pow_dvd_pow p₁ m₁.2).trans (Nat.ordProj_dvd n p₁)) hn.ne'
  have hdiv₂ : n / (n / p₂ ^ (m₂.1 + 1)) = p₂ ^ (m₂.1 + 1) :=
    Nat.div_div_self ((Nat.pow_dvd_pow p₂ m₂.2).trans (Nat.ordProj_dvd n p₂)) hn.ne'
  have hpow : p₁ ^ (m₁.1 + 1) = p₂ ^ (m₂.1 + 1) := by rw [← hdiv₁, ← hdiv₂, hcard_inf]
  have hp₁ : p₁.Prime := (Nat.mem_primeFactors.mp hp₁_mem).1
  have hp₂ : p₂.Prime := (Nat.mem_primeFactors.mp hp₂_mem).1
  have hp_eq : p₁ = p₂ := (Nat.prime_dvd_prime_iff_eq hp₁ hp₂).mp
    (hp₁.dvd_of_dvd_pow (hpow ▸ dvd_pow_self p₁ (Nat.succ_ne_zero _)))
  subst hp_eq
  have hm : m₁ = m₂ := Fin.ext (by have := Nat.pow_right_injective hp₁.one_lt hpow; omega)
  subst hm
  have hb : b₁.1 = b₂.1 := by
    by_cases hp2 : p₁ = 2
    · have h2q : 2 ∣ n / (n / p₁ ^ (m₁.1 + 1)) := by
        rw [hdiv₁, ← hp2]; exact dvd_pow_self p₁ (Nat.succ_ne_zero _)
      have heven : Even (n / (n / p₁ ^ (m₁.1 + 1))) := even_iff_two_dvd.mpr h2q
      have h2n : 2 ∣ n := h2q.trans (Nat.div_dvd_of_dvd hdvd₁)
      rw [dihedralNonRotRep_def, dihedralNonRotRep_def] at heq
      have hmem := (mem_orbit_dihedralSubgroup_iff_of_even hn hdvd₁ heven _ _).mp
        (heq ▸ MulAction.mem_orbit_self _)
      rw [ZMod.cast_natCast h2n, ZMod.cast_natCast h2n] at hmem
      have hlt₁ : b₁.1 < 2 := by have h := b₁.2; simp only [hp2, ↓reduceIte] at h; exact h
      have hlt₂ : b₂.1 < 2 := by have h := b₂.2; simp only [hp2, ↓reduceIte] at h; exact h
      have hv := congrArg ZMod.val hmem
      rwa [ZMod.val_natCast_of_lt hlt₁, ZMod.val_natCast_of_lt hlt₂] at hv
    · have h1 := b₁.2; have h2 := b₂.2; simp only [hp2, ↓reduceIte] at h1 h2; omega
  cases Fin.ext hb; rfl

private noncomputable def dihedralInfIrredRep {n : ℕ} (hn : 0 < n) :
    Unit ⊕ ((p : ↑n.primeFactors) × Fin (n.factorization p.1) × Fin (if p.1 = 2 then 2 else 1)) →
      {H : Subgroup (DihedralGroup n) // InfIrred H}
  | Sum.inl () => ⟨TauCeti.dihedralRotations n, infIrred_dihedralRotations n⟩
  | Sum.inr x => ⟨dihedralNonRotRep n x, (dihedralNonRotRep_mem hn x).1⟩

private lemma dihedralInfIrredRep_orbit_surj {n : ℕ} (hn : 0 < n)
    {H : Subgroup (DihedralGroup n)} (hH : InfIrred H) :
    ∃ i, MulAction.orbit (ConjAct (DihedralGroup n)) (dihedralInfIrredRep hn i).1 =
      MulAction.orbit (ConjAct (DihedralGroup n)) H := by
  by_cases hR : H ≤ TauCeti.dihedralRotations n
  · exact ⟨Sum.inl (), (infIrred_iff_eq_rotations_of_le_dihedralRotations hn hR).mp hH ▸ rfl⟩
  · obtain ⟨x, hx⟩ := dihedralNonRotRep_surj hn hH hR; exact ⟨Sum.inr x, hx⟩

private lemma dihedralInfIrredRep_orbit_inj {n : ℕ} (hn : 0 < n) :
    Function.Injective
      (fun i ↦ MulAction.orbit (ConjAct (DihedralGroup n)) (dihedralInfIrredRep hn i).1) := by
  have hne : ∀ x, MulAction.orbit (ConjAct (DihedralGroup n)) (TauCeti.dihedralRotations n) ≠
      MulAction.orbit (ConjAct (DihedralGroup n)) (dihedralNonRotRep n x) := fun x h ↦ by
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp (h ▸ MulAction.mem_orbit_self _)
    exact (dihedralNonRotRep_mem hn x).2
      ((Subgroup.pointwise_smul_le_pointwise_smul_iff (a := g)).mp
        (by rw [hg, (TauCeti.dihedralRotations_normal n).conjAct g]))
  rintro (⟨⟩ | x₁) (⟨⟩ | x₂) h
  exacts [rfl, absurd h (hne x₂), absurd h.symm (hne x₁),
    congrArg Sum.inr (dihedralNonRotRep_inj hn h)]

/-- For `0 < n`, the number of `ConjAct`-orbits of meet-irreducible subgroups of `DihedralGroup n`
equals `2 * n.factorization 2 + 1 + ∑ p ∈ n.primeFactors.erase 2, n.factorization p`. -/
theorem card_infIrred_orbits_dihedralGroup {n : ℕ} (hn : 0 < n) :
    Nat.card ((fun H : Subgroup (DihedralGroup n) ↦
        MulAction.orbit (ConjAct (DihedralGroup n)) H) '' {H | InfIrred H}) =
      2 * n.factorization 2 + 1 + ∑ p ∈ n.primeFactors.erase 2, n.factorization p := by
  rw [natCard_image_orbit_eq _ (fun i ↦ (dihedralInfIrredRep hn i).1)
    (fun i ↦ (dihedralInfIrredRep hn i).2) (fun _ hH ↦ dihedralInfIrredRep_orbit_surj hn hH)
    (dihedralInfIrredRep_orbit_inj hn), Nat.card_sum, Nat.card_unique, dihedralNonRotIndex_card]
  omega

/-- **Width of finite dihedral groups**: for `1 < n`, `transferWidth (DihedralGroup n)` equals
`2 * n.factorization 2 + 1 + ∑ p ∈ n.primeFactors.erase 2, n.factorization p`. -/
theorem transferWidth_dihedralGroup {n : ℕ} (hn : 1 < n) :
    transferWidth (DihedralGroup n) =
      2 * n.factorization 2 + 1 + ∑ p ∈ n.primeFactors.erase 2, n.factorization p := by
  have hpos : 0 < n := Nat.zero_lt_of_lt hn; have : NeZero n := ⟨hpos.ne'⟩
  rw [transferWidth_eq_card_infIrred_orbits, card_infIrred_orbits_dihedralGroup hpos]

/-- Indexed prime-factorization formula for `transferWidth (DihedralGroup n)` (`1 < n`). -/
theorem transferWidth_dihedralGroup_of_eq_two_pow_mul_prod {n m k : ℕ} {p : Fin k → ℕ}
    {i : Fin k → ℕ} (hn : 1 < n) (hp_inj : Function.Injective p)
    (hp_prime : ∀ ℓ, (p ℓ).Prime ∧ p ℓ ≠ 2) (hfac : n = 2 ^ m * ∏ ℓ : Fin k, p ℓ ^ i ℓ) :
    transferWidth (DihedralGroup n) = 2 * m + 1 + ∑ ℓ : Fin k, i ℓ := by
  have ⟨hm, hsum⟩ := factorization_two_pow_mul_prod hp_inj hp_prime hfac
  rw [transferWidth_dihedralGroup hn, hm, hsum]

/-- Explicit minimal generating set of `(⊤ : TransferSystem (DihedralGroup n))`, consisting of
`(TauCeti.dihedralRotations n, ⊤)` and `(dihedralNonRotRep n x, ⊤)`. -/
noncomputable def dihedralMinimalGeneratingSet (n : ℕ) :
    Set (Subgroup (DihedralGroup n) × Subgroup (DihedralGroup n)) :=
  insert (TauCeti.dihedralRotations n, ⊤)
    (Set.range fun x ↦ (dihedralNonRotRep n x, (⊤ : Subgroup (DihedralGroup n))))

/-- Definitional equation for `dihedralMinimalGeneratingSet`. -/
theorem dihedralMinimalGeneratingSet_def (n : ℕ) :
    dihedralMinimalGeneratingSet n = insert (TauCeti.dihedralRotations n, ⊤)
      (Set.range fun x ↦ (dihedralNonRotRep n x, (⊤ : Subgroup (DihedralGroup n)))) := rfl

/-- For `1 < n`, `dihedralMinimalGeneratingSet n` is a minimal generating set for
`(⊤ : TransferSystem (DihedralGroup n))`. -/
theorem isMinimalGeneratingSet_top_dihedralMinimalGeneratingSet {n : ℕ} (hn : 1 < n) :
    (⊤ : TransferSystem (DihedralGroup n)).IsMinimalGeneratingSet
      (dihedralMinimalGeneratingSet n) := by
  have hpos : 0 < n := Nat.zero_lt_of_lt hn; have : NeZero n := ⟨hpos.ne'⟩
  let q := fun i ↦ (Quotient.mk'' (dihedralInfIrredRep hpos i) :
    MulAction.orbitRel.Quotient (ConjAct (DihedralGroup n))
      {H : Subgroup (DihedralGroup n) // InfIrred H})
  have hq_inj : Function.Injective q := fun i₁ i₂ h ↦ by
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp (Quotient.eq''.mp h)
    exact dihedralInfIrredRep_orbit_inj hpos (MulAction.orbit_eq_iff.mpr
      (MulAction.mem_orbit_iff.mpr ⟨g, congrArg Subtype.val hg⟩))
  have hq_surj : Function.Surjective q := fun c ↦ by
    obtain ⟨⟨H, hH⟩, rfl⟩ := Quotient.exists_rep c
    obtain ⟨i, hi⟩ := dihedralInfIrredRep_orbit_surj hpos hH
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbit_eq_iff.mp hi)
    exact ⟨i, Quotient.eq''.mpr (MulAction.mem_orbit_iff.mpr ⟨g, Subtype.ext hg⟩)⟩
  let e := Equiv.ofBijective q ⟨hq_inj, hq_surj⟩
  have hmin := TransferSystem.isMinimalGeneratingSet_top_of_infIrred_rep
    (fun c ↦ (dihedralInfIrredRep hpos (e.symm c)).1)
    (fun c ↦ ⟨(dihedralInfIrredRep hpos (e.symm c)).2, e.apply_symm_apply c⟩)
  have hset : (Set.range fun c ↦
      ((dihedralInfIrredRep hpos (e.symm c)).1, (⊤ : Subgroup (DihedralGroup n)))) =
      dihedralMinimalGeneratingSet n := by
    ext p; rw [dihedralMinimalGeneratingSet_def, Set.mem_insert_iff, Set.mem_range, Set.mem_range]
    refine ⟨fun ⟨c, hp⟩ ↦ ?_, ?_⟩
    · subst hp; rcases e.symm c with ⟨⟨⟩⟩ | x
      exacts [Or.inl rfl, Or.inr ⟨x, rfl⟩]
    · rintro (rfl | ⟨x, rfl⟩)
      exacts [⟨e (Sum.inl ()), by rw [e.symm_apply_apply]; rfl⟩,
        ⟨e (Sum.inr x), by rw [e.symm_apply_apply]; rfl⟩]
  rwa [hset] at hmin

/-! ### 5. Worked Example: $D_{36}$ -/

/-- In `DihedralGroup 36`, `dihedralSubgroup 36 6 0` ($D_6$) is not meet-irreducible, since
`dihedralSubgroup 36 12 0 ⊓ dihedralSubgroup 36 18 0 = dihedralSubgroup 36 6 0`. -/
theorem not_isMeetIrreducible_dihedralSubgroup_thirtySix_six :
    ¬ IsMeetIrreducible (DihedralGroup.dihedralSubgroup 36 6 0) := by
  rw [isMeetIrreducible_iff_infIrred]; intro hinf
  have hmeet : dihedralSubgroup 36 12 0 ⊓ dihedralSubgroup 36 18 0 = dihedralSubgroup 36 6 0 :=
    dihedralSubgroup_inf_same (by decide) (by decide) (by decide) 0
  rcases hinf.2 hmeet with h12 | h18
  · exact absurd ((dihedralSubgroup_le_iff (by decide) (by decide) (by decide) 0 0).mp h12.le).1
      (by decide)
  · exact absurd ((dihedralSubgroup_le_iff (by decide) (by decide) (by decide) 0 0).mp h18.le).1
      (by decide)

/-- The transfer width of `DihedralGroup 36` ($36 = 2^2 \cdot 3^2$) equals `7`. -/
theorem transferWidth_dihedralGroup_thirtySix : transferWidth (DihedralGroup 36) = 7 := by
  let p : Fin 1 → ℕ := fun _ ↦ 3; let i : Fin 1 → ℕ := fun _ ↦ 2
  have hfac : (36 : ℕ) = 2 ^ 2 * ∏ ℓ : Fin 1, p ℓ ^ i ℓ := by
    rw [Fin.prod_univ_one]; norm_num [p, i]
  rw [transferWidth_dihedralGroup_of_eq_two_pow_mul_prod (n := 36) (m := 2) (k := 1) (p := p)
    (i := i) (by decide) (fun a b _ ↦ Subsingleton.elim a b) (fun _ ↦ ⟨by decide, by decide⟩) hfac]
  norm_num [i]

end Papers.arxiv_2511_13439
