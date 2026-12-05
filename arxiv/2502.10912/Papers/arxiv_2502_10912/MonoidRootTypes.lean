/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Colarusso, Sam Evens, "Orbits on a
   product of two flags and a line and the Bruhat order, I", arXiv:2502.10912,
   https://arxiv.org/abs/2502.10912, DOI: https://doi.org/10.1016/j.jpaa.2025.108100. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_10912.MonoidIntertwine

/-!
# Root-Type Trichotomy and Exotic Monoid Actions on $S_i$-Orbits

Section 5.3 (`\label{thm:intertwine}`(1)--(3) and `\label{r:exoticmonoid}`) of
Colarusso--Evens (`arXiv:2502.10912`) over an infinite field $K$.

## Main declarations

* `Papers.arxiv_2502_10912.stab_right_hasRootType_complexStable_iff`,
  `Papers.arxiv_2502_10912.stab_right_hasRootType_noncompactImaginary_iff`,
  `Papers.arxiv_2502_10912.stab_right_hasRootType_real_or_complexUnstable_iff`: right root-type
  trichotomy classifying each right simple root $\alpha_k \in \Pi_{\mathfrak{g}}$ for $S_i \cdot F$
  in terms of $(w, u^i) = \mathrm{Sh}_i(S_i \cdot F)$.
* `Papers.arxiv_2502_10912.leftFiberGroup`, `Papers.arxiv_2502_10912.HasLeftRootType`,
  `Papers.arxiv_2502_10912.stab_left_rootType_trichotomy`: left root-type trichotomy
  classifying each left extra root $\alpha_k \in \mathfrak{S}_i$ in terms of $w^{-1}$ and
  $(\sigma_i^{-1} u^i \sigma_i)^{-1}$.
* `Papers.arxiv_2502_10912.HasExtendedRootType`,
  `Papers.arxiv_2502_10912.stab_extended_rootType_trichotomy`: unified extended root-type
  trichotomy for $\alpha \in \mathfrak{S}_i \amalg \Pi_{\mathfrak{g}}$.

## Source correspondence

Source file: `Sinew.tex` (`arXiv:2502.10912`):

* `\label{thm:intertwine}`(1)--(3): `stab_right_hasRootType_complexStable_iff`,
  `stab_right_hasRootType_noncompactImaginary_iff`,
  `stab_right_hasRootType_real_or_complexUnstable_iff`, `leftFiberGroup`, `HasLeftRootType`,
  `stab_left_rootType_trichotomy`, `HasExtendedRootType`, `stab_extended_rootType_trichotomy`.
-/

public section

namespace Papers.arxiv_2502_10912

open Matrix Matrix.GeneralLinearGroup Module Module.CompleteFlag

/-! ### Theorem `\label{thm:intertwine}`(1)--(3): Root-type trichotomy -/

section RootTypeTrichotomy

variable {K : Type*} [Field K] {n : ℕ}

private lemma fiberGroup_orbit_inter_iff [DecidableEq K] (i : Fin n) (k : Fin (n - 1))
    (v : GL (Fin n) K) (x y : OnePoint K) :
    (Quotient.mk'' x : MulAction.orbitRel.Quotient (fiberGroup (borelLineStab K i) k v)
        (OnePoint K)) = Quotient.mk'' y ↔
      ((Quotient.mk'' x : MulAction.orbitRel.Quotient
          (fiberGroup (TauCeti.upperTriangularGroup (Fin n) K) k v) (OnePoint K)) =
        Quotient.mk'' y ∧
       (Quotient.mk'' x : MulAction.orbitRel.Quotient
          (fiberGroup (shiftedBorel K i) k v) (OnePoint K)) = Quotient.mk'' y) := by
  obtain ⟨p₁, rfl⟩ := exists_minimalParabolic_smul_infty (K := K) k x
  obtain ⟨p₂, rfl⟩ := exists_minimalParabolic_smul_infty (K := K) k y
  rw [← same_orbit_parabolicFiber_iff (borelLineStab K i) k v p₁ p₂,
    ← same_orbit_parabolicFiber_iff (TauCeti.upperTriangularGroup (Fin n) K) k v p₁ p₂,
    ← same_orbit_parabolicFiber_iff (shiftedBorel K i) k v p₁ p₂]
  constructor
  · intro h
    have hmem : (v * p₁.1) • stdCompleteFlag K n ∈
        MulAction.orbit (TauCeti.upperTriangularGroup (Fin n) K)
          ((v * p₂.1) • stdCompleteFlag K n) ∩
        MulAction.orbit (shiftedBorel K i) ((v * p₂.1) • stdCompleteFlag K n) := by
      rw [← stabOrbit_eq_borelOrbit_inter_shiftedBorelOrbit K i]
      exact Quotient.exact' h
    exact ⟨Quotient.sound' hmem.1, Quotient.sound' hmem.2⟩
  · rintro ⟨hB, hBi⟩
    have hmem : (v * p₁.1) • stdCompleteFlag K n ∈
        MulAction.orbit (borelLineStab K i) ((v * p₂.1) • stdCompleteFlag K n) := by
      rw [stabOrbit_eq_borelOrbit_inter_shiftedBorelOrbit K i]
      exact ⟨Quotient.exact' hB, Quotient.exact' hBi⟩
    exact Quotient.sound' hmem

private lemma fiberGroup_borel_orbit_of_lt (i : Fin n) (k : Fin (n - 1)) {v : GL (Fin n) K} :
    let w := (shareshianMap K i (Quotient.mk'' (v • stdCompleteFlag K n))).1
    (w ⟨k.val, by omega⟩ < w ⟨k.val + 1, by omega⟩ →
      HasGL2RootType (fiberGroup (TauCeti.upperTriangularGroup (Fin n) K) k v) .complexStable) ∧
    (w ⟨k.val + 1, by omega⟩ < w ⟨k.val, by omega⟩ →
      HasGL2RootType (fiberGroup (TauCeti.upperTriangularGroup (Fin n) K) k v)
        .complexUnstable) := by
  set w := (shareshianMap K i (Quotient.mk'' (v • stdCompleteFlag K n))).1
  obtain ⟨b, hb⟩ := MulAction.mem_orbit_iff.1
    (shareshianMap_mem_borelOrbit K i (v • stdCompleteFlag K n))
  refine ⟨fun hlt ↦ ?_, fun hgt ↦ ?_⟩
  · have hrt' := (hasRootType_orbit_invariant b.2 .complexStable).2
      ((borel_hasRootType_complexStable_iff (K := K) w k).2 hlt)
    rw [← Subgroup.smul_def, hb] at hrt'; exact hrt' v rfl
  · have hrt' := (hasRootType_orbit_invariant b.2 .complexUnstable).2
      ((borel_hasRootType_complexUnstable_iff (K := K) w k).2 hgt)
    rw [← Subgroup.smul_def, hb] at hrt'; exact hrt' v rfl

private lemma fiberGroup_shiftedBorel_orbit_of_lt (i : Fin n) (k : Fin (n - 1))
    {v : GL (Fin n) K} :
    let y := (iCycle i)⁻¹ * (shareshianMap K i (Quotient.mk'' (v • stdCompleteFlag K n))).2 *
      iCycle i
    (y ⟨k.val, by omega⟩ < y ⟨k.val + 1, by omega⟩ →
      HasGL2RootType (fiberGroup (shiftedBorel K i) k v) .complexStable) ∧
    (y ⟨k.val + 1, by omega⟩ < y ⟨k.val, by omega⟩ →
      HasGL2RootType (fiberGroup (shiftedBorel K i) k v) .complexUnstable) := by
  set u := (shareshianMap K i (Quotient.mk'' (v • stdCompleteFlag K n))).2
  set y := (iCycle i)⁻¹ * u * iCycle i
  have hFBi : v • stdCompleteFlag K n ∈ MulAction.orbit (shiftedBorel K i)
      (TauCeti.permutationGL (k := K) (iCycle i * y) • stdCompleteFlag K n) := by
    have h1 := shareshianMap_mem_shiftedBorelOrbit K i (v • stdCompleteFlag K n)
    rw [shiftedStdFlag_def, ← mul_smul, ← map_mul] at h1
    simpa only [y, u, show iCycle i * ((iCycle i)⁻¹ * u * iCycle i) = u * iCycle i by group]
      using h1
  obtain ⟨b, hb⟩ := MulAction.mem_orbit_iff.1 hFBi
  refine ⟨fun hlt ↦ ?_, fun hgt ↦ ?_⟩
  · have hrt' := (hasRootType_orbit_invariant b.2 .complexStable).2
      ((shiftedBorel_hasRootType_complexStable_iff (K := K) i y k).2 hlt)
    rw [← Subgroup.smul_def, hb] at hrt'; exact hrt' v rfl
  · have hrt' := (hasRootType_orbit_invariant b.2 .complexUnstable).2
      ((shiftedBorel_hasRootType_complexUnstable_iff (K := K) i y k).2 hgt)
    rw [← Subgroup.smul_def, hb] at hrt'; exact hrt' v rfl

/-- Orbit-intersection classification of `HasGL2RootType H` from two ambient groups `H₁, H₂`
whose `OnePoint K`-orbits intersect to the `H`-orbits. -/
private lemma hasGL2RootType_of_orbit_inter [Infinite K] [DecidableEq K]
    {H H₁ H₂ : Subgroup (GL (Fin 2) K)} (hH1 : H ≤ H₁) (hH2 : H ≤ H₂)
    (horb : ∀ x y : OnePoint K,
      (Quotient.mk'' x : MulAction.orbitRel.Quotient H (OnePoint K)) = Quotient.mk'' y ↔
        ((Quotient.mk'' x : MulAction.orbitRel.Quotient H₁ (OnePoint K)) = Quotient.mk'' y ∧
         (Quotient.mk'' x : MulAction.orbitRel.Quotient H₂ (OnePoint K)) = Quotient.mk'' y)) :
    (HasGL2RootType H₁ .complexStable → HasGL2RootType H₂ .complexStable →
      HasGL2RootType H .complexStable) ∧
    (HasGL2RootType H₁ .complexStable → HasGL2RootType H₂ .complexUnstable →
      HasGL2RootType H .noncompactImaginary) ∧
    (HasGL2RootType H₁ .complexUnstable → HasGL2RootType H₂ .complexStable →
      HasGL2RootType H .noncompactImaginary) ∧
    (HasGL2RootType H₁ .complexUnstable → HasGL2RootType H₂ .complexUnstable →
      HasGL2RootType H .real ∨ HasGL2RootType H .complexUnstable) := by
  have hmix {A B : Subgroup (GL (Fin 2) K)} (hHA : H ≤ A)
      (horb' : ∀ x y : OnePoint K,
        (Quotient.mk'' x : MulAction.orbitRel.Quotient H (OnePoint K)) = Quotient.mk'' y ↔
          ((Quotient.mk'' x : MulAction.orbitRel.Quotient A (OnePoint K)) = Quotient.mk'' y ∧
           (Quotient.mk'' x : MulAction.orbitRel.Quotient B (OnePoint K)) = Quotient.mk'' y))
      (hcs : HasGL2RootType A .complexStable) (hcu : HasGL2RootType B .complexUnstable) :
      HasGL2RootType H .noncompactImaginary := by
    obtain ⟨h1B, h1tr⟩ := (hasGL2RootType_complexStable_iff_orbit A).1 hcs
    obtain ⟨p, hpfix, h2tr⟩ := (hasGL2RootType_complexUnstable_iff_orbit B).1 hcu
    refine (hasGL2RootType_noncompactImaginary_iff_orbit H).2
      ⟨hHA.trans h1B, p, fun h hh ↦ ?_, fun x y hx hy ↦ ?_⟩
    · obtain ⟨a, ha⟩ := Quotient.exact'
        (((horb' (h • (p : OnePoint K)) (p : OnePoint K)).1
          (Quotient.sound' ⟨⟨h, hh⟩, rfl⟩)).2)
      change a.1 • (p : OnePoint K) = h • (p : OnePoint K) at ha
      rw [← ha, hpfix a.1 a.2]
    · obtain ⟨a, ha, hax⟩ := h1tr y x
      obtain ⟨b, hb, hbx⟩ := h2tr (y : OnePoint K) (x : OnePoint K)
        (fun h ↦ hy (OnePoint.coe_eq_coe.1 h)) (fun h ↦ hx (OnePoint.coe_eq_coe.1 h))
      obtain ⟨h, hh⟩ := Quotient.exact' ((horb' (x : OnePoint K) (y : OnePoint K)).2
        ⟨Quotient.sound' ⟨⟨a, ha⟩, hax⟩, Quotient.sound' ⟨⟨b, hb⟩, hbx⟩⟩)
      exact ⟨h.1⁻¹, inv_mem h.2, by simpa [Subgroup.smul_def] using congrArg (h.1⁻¹ • ·) hh.symm⟩
  refine ⟨fun h1 h2 ↦ ?_, hmix hH1 horb,
    fun h1 h2 ↦ hmix hH2 (fun x y ↦ (horb x y).trans and_comm) h2 h1, fun h1 h2 ↦ ?_⟩
  · obtain ⟨h1B, h1tr⟩ := (hasGL2RootType_complexStable_iff_orbit H₁).1 h1
    obtain ⟨_, h2tr⟩ := (hasGL2RootType_complexStable_iff_orbit H₂).1 h2
    refine (hasGL2RootType_complexStable_iff_orbit H).2 ⟨hH1.trans h1B, fun x y ↦ ?_⟩
    obtain ⟨a, ha, hax⟩ := h1tr y x; obtain ⟨b, hb, hbx⟩ := h2tr y x
    obtain ⟨h, hh⟩ := Quotient.exact' ((horb (x : OnePoint K) (y : OnePoint K)).2
      ⟨Quotient.sound' ⟨⟨a, ha⟩, hax⟩, Quotient.sound' ⟨⟨b, hb⟩, hbx⟩⟩)
    exact ⟨h.1⁻¹, inv_mem h.2, by simpa [Subgroup.smul_def] using congrArg (h.1⁻¹ • ·) hh.symm⟩
  · obtain ⟨p₁, hp₁fix, hp₁tr⟩ := (hasGL2RootType_complexUnstable_iff_orbit H₁).1 h1
    obtain ⟨p₂, hp₂fix, hp₂tr⟩ := (hasGL2RootType_complexUnstable_iff_orbit H₂).1 h2
    by_cases hp : p₁ = p₂
    · right; subst hp
      refine (hasGL2RootType_complexUnstable_iff_orbit H).2
        ⟨p₁, fun h hh ↦ hp₁fix h (hH1 hh), fun x y hx hy ↦ ?_⟩
      obtain ⟨a, ha, hax⟩ := hp₁tr y x hy hx; obtain ⟨b, hb, hbx⟩ := hp₂tr y x hy hx
      obtain ⟨h, hh⟩ := Quotient.exact' ((horb x y).2
        ⟨Quotient.sound' ⟨⟨a, ha⟩, hax⟩, Quotient.sound' ⟨⟨b, hb⟩, hbx⟩⟩)
      exact ⟨h.1⁻¹, inv_mem h.2, by simpa [Subgroup.smul_def] using congrArg (h.1⁻¹ • ·) hh.symm⟩
    · left
      have hpne : (p₁ : OnePoint K) ≠ (p₂ : OnePoint K) := fun h ↦ hp (OnePoint.coe_eq_coe.1 h)
      have hfix1 : ∀ h ∈ H, h • (p₁ : OnePoint K) = (p₁ : OnePoint K) :=
        fun h hh ↦ hp₁fix h (hH1 hh)
      have hfix2 : ∀ h ∈ H, h • (p₂ : OnePoint K) = (p₂ : OnePoint K) :=
        fun h hh ↦ hp₂fix h (hH2 hh)
      have htr : ∀ x y : OnePoint K, x ≠ (p₁ : OnePoint K) → x ≠ (p₂ : OnePoint K) →
          y ≠ (p₁ : OnePoint K) → y ≠ (p₂ : OnePoint K) → ∃ h ∈ H, h • x = y := by
        intro x y hx1 hx2 hy1 hy2
        obtain ⟨a, ha, hax⟩ := hp₁tr y x hy1 hx1; obtain ⟨b, hb, hbx⟩ := hp₂tr y x hy2 hx2
        obtain ⟨h, hh⟩ := Quotient.exact' ((horb x y).2
          ⟨Quotient.sound' ⟨⟨a, ha⟩, hax⟩, Quotient.sound' ⟨⟨b, hb⟩, hbx⟩⟩)
        exact ⟨h.1⁻¹, inv_mem h.2, by simpa [Subgroup.smul_def] using congrArg (h.1⁻¹ • ·) hh.symm⟩
      refine (hasGL2RootType_real_iff_orbit H).2 ⟨fun hHB ↦ ?_, p₁, p₂, hpne,
        fun h hh ↦ ⟨Or.inl (hfix1 h hh), Or.inr (hfix2 h hh)⟩,
        fun x y hx1 hx2 hy1 hy2 ↦ let ⟨h, hh, hxy⟩ := htr x y hx1 hx2 hy1 hy2
          ⟨h, hh, hfix1 h hh, hfix2 h hh, hxy⟩⟩
      obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset ({p₁, p₂} : Finset K)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
      obtain ⟨h, hh, hinf⟩ := htr OnePoint.infty (c : OnePoint K) (by simp) (by simp)
        (fun h ↦ hc.1 (OnePoint.coe_eq_coe.1 h)) (fun h ↦ hc.2 (OnePoint.coe_eq_coe.1 h))
      rw [OnePoint.smul_infty_eq_self_iff.2 (TauCeti.GL2Borel.mem_iff.1 (hHB hh))] at hinf
      exact OnePoint.infty_ne_coe c hinf

private lemma hasGL2RootType_stab_of_cases [Infinite K] (i : Fin n)
    (k : Fin (n - 1)) (v : GL (Fin n) K) :
    let w := (shareshianMap K i (Quotient.mk'' (v • stdCompleteFlag K n))).1
    let y := (iCycle i)⁻¹ * (shareshianMap K i (Quotient.mk'' (v • stdCompleteFlag K n))).2 *
      iCycle i
    (w ⟨k.val, by omega⟩ < w ⟨k.val + 1, by omega⟩ ∧
        y ⟨k.val, by omega⟩ < y ⟨k.val + 1, by omega⟩ →
      HasGL2RootType (fiberGroup (borelLineStab K i) k v) .complexStable) ∧
    (((w ⟨k.val, by omega⟩ < w ⟨k.val + 1, by omega⟩ ∧
          y ⟨k.val + 1, by omega⟩ < y ⟨k.val, by omega⟩) ∨
        (w ⟨k.val + 1, by omega⟩ < w ⟨k.val, by omega⟩ ∧
          y ⟨k.val, by omega⟩ < y ⟨k.val + 1, by omega⟩)) →
      HasGL2RootType (fiberGroup (borelLineStab K i) k v) .noncompactImaginary) ∧
    (w ⟨k.val + 1, by omega⟩ < w ⟨k.val, by omega⟩ ∧
        y ⟨k.val + 1, by omega⟩ < y ⟨k.val, by omega⟩ →
      HasGL2RootType (fiberGroup (borelLineStab K i) k v) .real ∨
        HasGL2RootType (fiberGroup (borelLineStab K i) k v) .complexUnstable) := by
  classical
  have hH_le_B : fiberGroup (borelLineStab K i) k v ≤
      fiberGroup (TauCeti.upperTriangularGroup (Fin n) K) k v := fun A hA ↦ by
    obtain ⟨p, hp, hA'⟩ := mem_fiberGroup_iff.1 hA
    exact mem_fiberGroup_iff.2 ⟨p, (borelLineStab_def K i ▸ hp).1, hA'⟩
  have hH_le_Bi : fiberGroup (borelLineStab K i) k v ≤
      fiberGroup (shiftedBorel K i) k v := fun A hA ↦ by
    obtain ⟨p, hp, hA'⟩ := mem_fiberGroup_iff.1 hA
    have hp' : v * p.1 * v⁻¹ ∈ TauCeti.upperTriangularGroup (Fin n) K ⊓ shiftedBorel K i := by
      rwa [inter_shiftedBorel_eq_borelLineStab]
    exact mem_fiberGroup_iff.2 ⟨p, hp'.2, hA'⟩
  have hB := fiberGroup_borel_orbit_of_lt (K := K) i k (v := v)
  have hBi := fiberGroup_shiftedBorel_orbit_of_lt (K := K) i k (v := v)
  have hcl := hasGL2RootType_of_orbit_inter hH_le_B hH_le_Bi (fiberGroup_orbit_inter_iff i k v)
  exact ⟨fun ⟨hw, hy⟩ ↦ hcl.1 (hB.1 hw) (hBi.1 hy),
    fun h ↦ h.elim (fun ⟨hw, hy⟩ ↦ hcl.2.1 (hB.1 hw) (hBi.2 hy))
      (fun ⟨hw, hy⟩ ↦ hcl.2.2.1 (hB.2 hw) (hBi.1 hy)),
    fun ⟨hw, hy⟩ ↦ hcl.2.2.2 (hB.2 hw) (hBi.2 hy)⟩

/-- Theorem `\label{thm:intertwine}`(1) for right roots $k \in \Pi_{\mathfrak{g}}$:
$k$ is complex stable for $S_i \cdot F$ iff $k$ is complex stable for both $w$ and $u^i$. -/
theorem stab_right_hasRootType_complexStable_iff [Infinite K] (i : Fin n) (k : Fin (n - 1))
    (F : CompleteFlag K n (Fin n → K)) :
    let p := shareshianMap K i (Quotient.mk'' F)
    let y := (iCycle i)⁻¹ * p.2 * iCycle i
    HasRootType (borelLineStab K i) k F .complexStable ↔
      p.1 ⟨k.val, by omega⟩ < p.1 ⟨k.val + 1, by omega⟩ ∧
        y ⟨k.val, by omega⟩ < y ⟨k.val + 1, by omega⟩ := by
  classical
  obtain ⟨v, rfl⟩ := exists_gl_smul_stdCompleteFlag F
  set w := (shareshianMap K i (Quotient.mk'' (v • stdCompleteFlag K n))).1
  set y := (iCycle i)⁻¹ * (shareshianMap K i (Quotient.mk'' (v • stdCompleteFlag K n))).2 *
    iCycle i
  have hcases := hasGL2RootType_stab_of_cases (K := K) i k v
  refine ⟨fun h ↦ ?_, fun h ↦ hasRootType_iff_exists.2 ⟨v, rfl, hcases.1 h⟩⟩
  have h0 := h v rfl
  have hklt : (⟨k.val, by omega⟩ : Fin n) < ⟨k.val + 1, by omega⟩ :=
    Fin.lt_def.2 (Nat.lt_succ_self k.val)
  rcases lt_or_gt_of_ne (w.injective.ne hklt.ne) with hw | hw <;>
  rcases lt_or_gt_of_ne (y.injective.ne hklt.ne) with hy | hy
  · exact ⟨hw, hy⟩
  · exact absurd (hasGL2RootType_disjoint h0 (hcases.2.1 (Or.inl ⟨hw, hy⟩))) (by decide)
  · exact absurd (hasGL2RootType_disjoint h0 (hcases.2.1 (Or.inr ⟨hw, hy⟩))) (by decide)
  · rcases hcases.2.2 ⟨hw, hy⟩ with hr | hcu
    · exact absurd (hasGL2RootType_disjoint h0 hr) (by decide)
    · exact absurd (hasGL2RootType_disjoint h0 hcu) (by decide)

/-- Theorem `\label{thm:intertwine}`(2) for right roots $k \in \Pi_{\mathfrak{g}}$:
$k$ is noncompact imaginary for $S_i \cdot F$ iff $k$ is complex stable for exactly one of
$w$ and $u^i$ and unstable for the other. -/
theorem stab_right_hasRootType_noncompactImaginary_iff [Infinite K] (i : Fin n) (k : Fin (n - 1))
    (F : CompleteFlag K n (Fin n → K)) :
    let p := shareshianMap K i (Quotient.mk'' F)
    let y := (iCycle i)⁻¹ * p.2 * iCycle i
    HasRootType (borelLineStab K i) k F .noncompactImaginary ↔
      (p.1 ⟨k.val, by omega⟩ < p.1 ⟨k.val + 1, by omega⟩ ∧
          y ⟨k.val + 1, by omega⟩ < y ⟨k.val, by omega⟩) ∨
        (p.1 ⟨k.val + 1, by omega⟩ < p.1 ⟨k.val, by omega⟩ ∧
          y ⟨k.val, by omega⟩ < y ⟨k.val + 1, by omega⟩) := by
  classical
  obtain ⟨v, rfl⟩ := exists_gl_smul_stdCompleteFlag F
  set w := (shareshianMap K i (Quotient.mk'' (v • stdCompleteFlag K n))).1
  set y := (iCycle i)⁻¹ * (shareshianMap K i (Quotient.mk'' (v • stdCompleteFlag K n))).2 *
    iCycle i
  have hcases := hasGL2RootType_stab_of_cases (K := K) i k v
  refine ⟨fun h ↦ ?_, fun h ↦ hasRootType_iff_exists.2 ⟨v, rfl, hcases.2.1 h⟩⟩
  have h0 := h v rfl
  have hklt : (⟨k.val, by omega⟩ : Fin n) < ⟨k.val + 1, by omega⟩ :=
    Fin.lt_def.2 (Nat.lt_succ_self k.val)
  rcases lt_or_gt_of_ne (w.injective.ne hklt.ne) with hw | hw <;>
  rcases lt_or_gt_of_ne (y.injective.ne hklt.ne) with hy | hy
  · exact absurd (hasGL2RootType_disjoint h0 (hcases.1 ⟨hw, hy⟩)) (by decide)
  · exact Or.inl ⟨hw, hy⟩
  · exact Or.inr ⟨hw, hy⟩
  · rcases hcases.2.2 ⟨hw, hy⟩ with hr | hcu
    · exact absurd (hasGL2RootType_disjoint h0 hr) (by decide)
    · exact absurd (hasGL2RootType_disjoint h0 hcu) (by decide)

/-- Theorem `\label{thm:intertwine}`(3) for right roots $k \in \Pi_{\mathfrak{g}}$:
$k$ is real or complex unstable for $S_i \cdot F$ iff $k$ is complex unstable for both $w$
and $u^i$. -/
theorem stab_right_hasRootType_real_or_complexUnstable_iff [Infinite K] (i : Fin n)
    (k : Fin (n - 1)) (F : CompleteFlag K n (Fin n → K)) :
    let p := shareshianMap K i (Quotient.mk'' F)
    let y := (iCycle i)⁻¹ * p.2 * iCycle i
    (HasRootType (borelLineStab K i) k F .real ∨
        HasRootType (borelLineStab K i) k F .complexUnstable) ↔
      p.1 ⟨k.val + 1, by omega⟩ < p.1 ⟨k.val, by omega⟩ ∧
        y ⟨k.val + 1, by omega⟩ < y ⟨k.val, by omega⟩ := by
  classical
  obtain ⟨v, rfl⟩ := exists_gl_smul_stdCompleteFlag F
  set w := (shareshianMap K i (Quotient.mk'' (v • stdCompleteFlag K n))).1
  set y := (iCycle i)⁻¹ * (shareshianMap K i (Quotient.mk'' (v • stdCompleteFlag K n))).2 *
    iCycle i
  have hcases := hasGL2RootType_stab_of_cases (K := K) i k v
  refine ⟨fun h ↦ ?_, fun h ↦ (hcases.2.2 h).imp
    (fun hr ↦ hasRootType_iff_exists.2 ⟨v, rfl, hr⟩)
    (fun hcu ↦ hasRootType_iff_exists.2 ⟨v, rfl, hcu⟩)⟩
  have hklt : (⟨k.val, by omega⟩ : Fin n) < ⟨k.val + 1, by omega⟩ :=
    Fin.lt_def.2 (Nat.lt_succ_self k.val)
  rcases lt_or_gt_of_ne (w.injective.ne hklt.ne) with hw | hw <;>
  rcases lt_or_gt_of_ne (y.injective.ne hklt.ne) with hy | hy
  · rcases h with hr | hcu
    · exact absurd (hasGL2RootType_disjoint (hr v rfl) (hcases.1 ⟨hw, hy⟩)) (by decide)
    · exact absurd (hasGL2RootType_disjoint (hcu v rfl) (hcases.1 ⟨hw, hy⟩)) (by decide)
  · rcases h with hr | hcu
    · exact absurd (hasGL2RootType_disjoint (hr v rfl) (hcases.2.1 (Or.inl ⟨hw, hy⟩))) (by decide)
    · exact absurd (hasGL2RootType_disjoint (hcu v rfl) (hcases.2.1 (Or.inl ⟨hw, hy⟩))) (by decide)
  · rcases h with hr | hcu
    · exact absurd (hasGL2RootType_disjoint (hr v rfl) (hcases.2.1 (Or.inr ⟨hw, hy⟩))) (by decide)
    · exact absurd (hasGL2RootType_disjoint (hcu v rfl) (hcases.2.1 (Or.inr ⟨hw, hy⟩))) (by decide)
  · exact ⟨hw, hy⟩

/-- Left fiber subgroup for the first-factor action by $k \in \mathfrak{S}_i$ at $F = v \cdot
\mathcal{E}$: Levi projection of $\mathrm{Stab}_{P_k}([e_i]) \cap (v B v^{-1})$ inside
$\mathrm{GL}_2(K)$. -/
def leftFiberGroup (i : Fin n) (k : Fin (n - 1)) (v : GL (Fin n) K) : Subgroup (GL (Fin 2) K) :=
  ((((TauCeti.upperTriangularGroup (Fin n) K).map (MulAut.conj v).toMonoidHom) ⊓
    leftParabolicLineStab K i k).subgroupOf (minimalParabolic n K k)).map
    (minimalParabolicToGL2 n K k)

/-- Left root type of $k \in \mathfrak{S}_i$ for $S_i \cdot F$ (`\label{d:roottype}` applied to
the first factor in $\mathrm{Fl}_n \times \mathrm{Fl}_n \times \mathbb{P}(K^n)$). -/
@[expose] def HasLeftRootType (i : Fin n) (k : Fin (n - 1)) (F : CompleteFlag K n (Fin n → K))
    (t : RootType) : Prop :=
  ∀ v : GL (Fin n) K, v • stdCompleteFlag K n = F → HasGL2RootType (leftFiberGroup i k v) t

/-- Left fiber subgroup membership characterization. -/
theorem mem_leftFiberGroup_iff (i : Fin n) (k : Fin (n - 1)) (v : GL (Fin n) K)
    {A : GL (Fin 2) K} : A ∈ leftFiberGroup i k v ↔
      ∃ p : minimalParabolic n K k,
        p.1 ∈ leftParabolicLineStab K i k ∧
        v⁻¹ * p.1 * v ∈ TauCeti.upperTriangularGroup (Fin n) K ∧
        minimalParabolicToGL2 n K k p = A := by
  simp only [leftFiberGroup, Subgroup.mem_map, Subgroup.mem_subgroupOf, Subgroup.mem_inf,
    MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  refine exists_congr fun p ↦ ⟨?_, ?_⟩
  · rintro ⟨⟨⟨b, hb, hbp⟩, hpS⟩, hA⟩
    refine ⟨hpS, ?_, hA⟩
    rwa [show v⁻¹ * p.1 * v = b by rw [← hbp]; group]
  · rintro ⟨hpS, hvpB, hA⟩
    exact ⟨⟨⟨v⁻¹ * p.1 * v, hvpB, by group⟩, hpS⟩, hA⟩

/-- Frame invariance of `leftFiberGroup i k v`. -/
theorem leftFiberGroup_congr {i : Fin n} {k : Fin (n - 1)} {v v' : GL (Fin n) K}
    (hv' : v' • stdCompleteFlag K n = v • stdCompleteFlag K n) :
    leftFiberGroup i k v' = leftFiberGroup i k v := by
  have hb : v⁻¹ * v' ∈ TauCeti.upperTriangularGroup (Fin n) K := by
    rw [← stabilizer_stdCompleteFlag, MulAction.mem_stabilizer_iff, mul_smul, hv', inv_smul_smul]
  ext A; simp only [mem_leftFiberGroup_iff]
  refine exists_congr fun p ↦ and_congr_right fun _ ↦ and_congr_left fun _ ↦
    ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact (show (v⁻¹ * v') * (v'⁻¹ * p.1 * v') * (v⁻¹ * v')⁻¹ = v⁻¹ * p.1 * v by group) ▸
      mul_mem (mul_mem hb h) (inv_mem hb)
  · exact (show (v⁻¹ * v')⁻¹ * (v⁻¹ * p.1 * v) * (v⁻¹ * v') = v'⁻¹ * p.1 * v' by group) ▸
      mul_mem (mul_mem (inv_mem hb) h) hb

/-- Equivalence between `borelLineStab K i`-orbits on `leftParabolicLineStab K i k`-fibers and
`leftFiberGroup i k v`-orbits on $\mathbb{P}^1(K)$. -/
theorem same_orbit_leftParabolicFiber_iff [DecidableEq K] (i : Fin n) (k : Fin (n - 1))
    (v : GL (Fin n) K) (p₁ p₂ : minimalParabolic n K k)
    (hp₁ : p₁.1 ∈ leftParabolicLineStab K i k) (hp₂ : p₂.1 ∈ leftParabolicLineStab K i k) :
    (Quotient.mk'' (p₁.1⁻¹ • (v • stdCompleteFlag K n)) :
        MulAction.orbitRel.Quotient (borelLineStab K i) (CompleteFlag K n (Fin n → K))) =
      Quotient.mk'' (p₂.1⁻¹ • (v • stdCompleteFlag K n)) ↔
      (Quotient.mk'' (minimalParabolicToGL2 n K k p₁ • (OnePoint.infty : OnePoint K)) :
          MulAction.orbitRel.Quotient (leftFiberGroup i k v) (OnePoint K)) =
        Quotient.mk'' (minimalParabolicToGL2 n K k p₂ • (OnePoint.infty : OnePoint K)) := by
  constructor <;> intro h
  · obtain ⟨s, hs⟩ := Quotient.exact' h
    change s.1 • (p₂.1⁻¹ • (v • stdCompleteFlag K n)) = p₁.1⁻¹ • (v • stdCompleteFlag K n) at hs
    have hq_mem : p₁.1 * s.1 * p₂.1⁻¹ ∈ leftParabolicLineStab K i k :=
      mul_mem (mul_mem hp₁ (borelLineStab_le_leftParabolicLineStab K i k s.2)) (inv_mem hp₂)
    have hq_B : v⁻¹ * (p₁.1 * s.1 * p₂.1⁻¹) * v ∈ TauCeti.upperTriangularGroup (Fin n) K := by
      rw [← stabilizer_stdCompleteFlag, MulAction.mem_stabilizer_iff, mul_smul, mul_smul, mul_smul,
        mul_smul, hs, smul_inv_smul, inv_smul_smul]
    have hq_P : p₁.1 * s.1 * p₂.1⁻¹ ∈ minimalParabolic n K k := by
      have hm := hq_mem; rw [leftParabolicLineStab_def] at hm; exact hm.1
    let q : minimalParabolic n K k := ⟨p₁.1 * s.1 * p₂.1⁻¹, hq_P⟩
    have hqA : minimalParabolicToGL2 n K k q ∈ leftFiberGroup i k v :=
      (mem_leftFiberGroup_iff i k v).2 ⟨q, hq_mem, hq_B, rfl⟩
    have hs_B : s.1 ∈ TauCeti.upperTriangularGroup (Fin n) K :=
      (mem_borelLineStab_iff K i).1 s.2 |>.1
    have hs_B2 : minimalParabolicToGL2 n K k
        ⟨s.1, upperTriangularGroup_le_minimalParabolic n K k hs_B⟩ ∈ TauCeti.GL2Borel K :=
      (minimalParabolicToGL2_mem_gl2Borel_iff k _).2 hs_B
    refine Quotient.sound' ⟨⟨minimalParabolicToGL2 n K k q, hqA⟩, ?_⟩
    change minimalParabolicToGL2 n K k q •
      (minimalParabolicToGL2 n K k p₂ • (OnePoint.infty : OnePoint K)) = _
    have hqp : q * p₂ = p₁ * ⟨s.1, upperTriangularGroup_le_minimalParabolic n K k hs_B⟩ :=
      Subtype.ext (by change p₁.1 * s.1 * p₂.1⁻¹ * p₂.1 = p₁.1 * s.1; group)
    rw [← mul_smul, ← map_mul, hqp, map_mul, mul_smul,
      OnePoint.smul_infty_eq_self_iff.2 (TauCeti.GL2Borel.mem_iff.1 hs_B2)]
  · obtain ⟨A, hA⟩ := Quotient.exact' h
    obtain ⟨q, hqS, hqB, hqA⟩ := (mem_leftFiberGroup_iff i k v).1 A.2
    change A.1 • (minimalParabolicToGL2 n K k p₂ • (OnePoint.infty : OnePoint K)) = _ at hA
    rw [← hqA, ← mul_smul, ← map_mul] at hA
    have hs_B : (p₁⁻¹ * (q * p₂) : minimalParabolic n K k).1 ∈
        TauCeti.upperTriangularGroup (Fin n) K := by
      rw [← minimalParabolicToGL2_mem_gl2Borel_iff, map_mul, map_inv,
        ← TauCeti.GL2Borel.stabilizer_infty K, MulAction.mem_stabilizer_iff, mul_smul, hA,
        inv_smul_smul]
    have hs_line : (p₁⁻¹ * (q * p₂) : minimalParabolic n K k).1 ∈
        MulAction.stabilizer (GL (Fin n) K) (stdLine K i) := by
      have hm := mul_mem (inv_mem hp₁) (mul_mem hqS hp₂)
      rw [leftParabolicLineStab_def] at hm; exact hm.2
    have hs_S : (p₁⁻¹ * (q * p₂) : minimalParabolic n K k).1 ∈ borelLineStab K i := by
      rw [borelLineStab_def]; exact ⟨hs_B, hs_line⟩
    refine Quotient.sound' ⟨⟨_, hs_S⟩, ?_⟩
    have hqBinv : v⁻¹ * q.1⁻¹ * v ∈ TauCeti.upperTriangularGroup (Fin n) K := by
      have hm := inv_mem hqB
      rwa [show (v⁻¹ * q.1 * v)⁻¹ = v⁻¹ * q.1⁻¹ * v by group] at hm
    have hqfix : (v⁻¹ * q.1⁻¹ * v) • stdCompleteFlag K n = stdCompleteFlag K n :=
      MulAction.mem_stabilizer_iff.1 ((stabilizer_stdCompleteFlag K n).symm ▸ hqBinv)
    change (p₁.1⁻¹ * (q.1 * p₂.1)) • (p₂.1⁻¹ • (v • stdCompleteFlag K n)) =
      p₁.1⁻¹ • (v • stdCompleteFlag K n)
    conv_lhs => rw [← hqfix]
    rw [← mul_smul, ← mul_smul, ← mul_smul, ← mul_smul]
    congr 1; group

/-- Theorem `\label{thm:intertwine}`(1)--(3) for left roots $k \in \mathfrak{S}_i$:
comparing `leftFiberGroup i k v` against the left $B$- and $B^i$-fiber groups gives the exact
trichotomy in terms of $w^{-1}(k) \lessgtr w^{-1}(k + 1)$ and
$y^{-1}(k') \lessgtr y^{-1}(k' + 1)$ where $y = \sigma_i^{-1} u^i \sigma_i$. -/
theorem stab_left_rootType_trichotomy [Infinite K] (i : Fin n) (k : Fin (n - 1))
    (hk : IsLeftExtraRoot i k) (F : CompleteFlag K n (Fin n → K)) :
    let p := shareshianMap K i (Quotient.mk'' F)
    let y := (iCycle i)⁻¹ * p.2 * iCycle i
    let k' := extraRootToShiftedIdx k hk
    (HasLeftRootType i k F .complexStable ↔
      p.1⁻¹ ⟨k.val, by omega⟩ < p.1⁻¹ ⟨k.val + 1, by omega⟩ ∧
        y⁻¹ ⟨k'.val, by omega⟩ < y⁻¹ ⟨k'.val + 1, by omega⟩) ∧
    (HasLeftRootType i k F .noncompactImaginary ↔
      (p.1⁻¹ ⟨k.val, by omega⟩ < p.1⁻¹ ⟨k.val + 1, by omega⟩ ∧
          y⁻¹ ⟨k'.val + 1, by omega⟩ < y⁻¹ ⟨k'.val, by omega⟩) ∨
        (p.1⁻¹ ⟨k.val + 1, by omega⟩ < p.1⁻¹ ⟨k.val, by omega⟩ ∧
          y⁻¹ ⟨k'.val, by omega⟩ < y⁻¹ ⟨k'.val + 1, by omega⟩)) ∧
    ((HasLeftRootType i k F .real ∨ HasLeftRootType i k F .complexUnstable) ↔
      p.1⁻¹ ⟨k.val + 1, by omega⟩ < p.1⁻¹ ⟨k.val, by omega⟩ ∧
        y⁻¹ ⟨k'.val + 1, by omega⟩ < y⁻¹ ⟨k'.val, by omega⟩) := by
  classical
  obtain ⟨v, rfl⟩ := exists_gl_smul_stdCompleteFlag F
  set w := (shareshianMap K i (Quotient.mk'' (v • stdCompleteFlag K n))).1
  set u := (shareshianMap K i (Quotient.mk'' (v • stdCompleteFlag K n))).2
  set y := (iCycle i)⁻¹ * u * iCycle i
  set k' := extraRootToShiftedIdx k hk
  have hinv_frame (v' : GL (Fin n) K) (hv' : v' • stdCompleteFlag K n = v • stdCompleteFlag K n) :
      leftFiberGroup i k v' = leftFiberGroup i k v := by
    have hb : v⁻¹ * v' ∈ TauCeti.upperTriangularGroup (Fin n) K := by
      rw [← stabilizer_stdCompleteFlag, MulAction.mem_stabilizer_iff, mul_smul, hv', inv_smul_smul]
    ext A; simp only [mem_leftFiberGroup_iff]
    refine exists_congr fun p ↦ and_congr_right fun _ ↦ and_congr_left fun _ ↦
      ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · exact (show (v⁻¹ * v') * (v'⁻¹ * p.1 * v') * (v⁻¹ * v')⁻¹ = v⁻¹ * p.1 * v by group) ▸
        mul_mem (mul_mem hb h) (inv_mem hb)
    · exact (show (v⁻¹ * v')⁻¹ * (v⁻¹ * p.1 * v) * (v⁻¹ * v') = v'⁻¹ * p.1 * v' by group) ▸
        mul_mem (mul_mem (inv_mem hb) h) hb
  have hHL_iff (t : RootType) : HasLeftRootType i k (v • stdCompleteFlag K n) t ↔
      HasGL2RootType (leftFiberGroup i k v) t :=
    ⟨fun h ↦ h v rfl, fun h v' hv' ↦ hinv_frame v' hv' ▸ h⟩
  let H := leftFiberGroup i k v
  let HB := fiberGroup (TauCeti.upperTriangularGroup (Fin n) K) k v⁻¹
  let HBi := fiberGroup (TauCeti.upperTriangularGroup (Fin n) K) k'
    (v⁻¹ * TauCeti.permutationGL (k := K) (iCycle i))
  have hH_le_B : H ≤ HB := fun A hA ↦ by
    obtain ⟨p, -, hpB, rfl⟩ := (mem_leftFiberGroup_iff i k v).1 hA
    exact mem_fiberGroup_iff.2 ⟨p, by simpa using hpB, rfl⟩
  have hconj_GL2 (s : GL (Fin n) K) (hs : s ∈ leftParabolicLineStab K i k) :
      minimalParabolicToGL2 n K k' ⟨(TauCeti.permutationGL (k := K) (iCycle i))⁻¹ * s *
        TauCeti.permutationGL (k := K) (iCycle i),
        leftParabolicLineStab_le_shiftedParabolic hk hs⟩ =
      minimalParabolicToGL2 n K k ⟨s, (leftParabolicLineStab_def K i k ▸ hs).1⟩ := by
    refine Units.ext (Matrix.ext fun a b ↦ ?_)
    rw [minimalParabolicToGL2_apply, minimalParabolicToGL2_apply,
      TauCeti.coe_permutationGL_inv_mul_mul_permutationGL_apply (k := K) (iCycle i) s]
    by_cases hlt : k.val + 1 < i.val
    · have hk' : k'.val = k.val + 1 := by simp [k', extraRootToShiftedIdx_def, hlt]
      have h0 : iCycle i ⟨k'.val, by omega⟩ = ⟨k.val, by omega⟩ := by
        rw [iCycle_apply_of_pos_le (by dsimp; omega) (Fin.le_def.2 (by dsimp; omega))]
        exact Fin.ext (by dsimp; omega)
      have h1 : iCycle i ⟨k'.val + 1, by omega⟩ = ⟨k.val + 1, by omega⟩ := by
        rw [iCycle_apply_of_pos_le (by dsimp; omega) (Fin.le_def.2 (by dsimp; omega))]
        exact Fin.ext (by dsimp; omega)
      fin_cases a <;> fin_cases b <;> simp [h0, h1]
    · have hgt : i.val < k.val := hk.resolve_left hlt
      have hk' : k'.val = k.val := by simp [k', extraRootToShiftedIdx_def, hlt]
      have h0 : iCycle i ⟨k'.val, by omega⟩ = ⟨k.val, by omega⟩ := by
        rw [iCycle_apply_of_gt (Fin.lt_def.2 (by dsimp; omega))]; exact Fin.ext hk'
      have h1 : iCycle i ⟨k'.val + 1, by omega⟩ = ⟨k.val + 1, by omega⟩ := by
        rw [iCycle_apply_of_gt (Fin.lt_def.2 (by dsimp; omega))]; exact Fin.ext (by dsimp; omega)
      fin_cases a <;> fin_cases b <;> simp [h0, h1]
  have hH_le_Bi : H ≤ HBi := fun A hA ↦ by
    obtain ⟨p, hpS, hpB, rfl⟩ := (mem_leftFiberGroup_iff i k v).1 hA
    let q : minimalParabolic n K k' := ⟨(TauCeti.permutationGL (k := K) (iCycle i))⁻¹ * p.1 *
      TauCeti.permutationGL (k := K) (iCycle i), leftParabolicLineStab_le_shiftedParabolic hk hpS⟩
    refine mem_fiberGroup_iff.2 ⟨q, ?_, hconj_GL2 p.1 hpS⟩
    rwa [show v⁻¹ * TauCeti.permutationGL (k := K) (iCycle i) * q.1 *
      (v⁻¹ * TauCeti.permutationGL (k := K) (iCycle i))⁻¹ = v⁻¹ * p.1 * v by
        dsimp only [q]; group]
  have hlift (x : OnePoint K) : ∃ p : minimalParabolic n K k,
      p.1 ∈ leftParabolicLineStab K i k ∧
      minimalParabolicToGL2 n K k p • (OnePoint.infty : OnePoint K) = x := by
    obtain ⟨q, hq⟩ := exists_minimalParabolic_smul_infty (K := K) k x
    obtain ⟨s, hs, hsq⟩ := minimalParabolicToGL2_leftParabolicLineStab_surjective hk
      (minimalParabolicToGL2 n K k q)
    exact ⟨s, hs, by rw [hsq, hq]⟩
  have horb (x y' : OnePoint K) :
      (Quotient.mk'' x : MulAction.orbitRel.Quotient H (OnePoint K)) = Quotient.mk'' y' ↔
        ((Quotient.mk'' x : MulAction.orbitRel.Quotient HB (OnePoint K)) = Quotient.mk'' y' ∧
         (Quotient.mk'' x : MulAction.orbitRel.Quotient HBi (OnePoint K)) = Quotient.mk'' y') := by
    obtain ⟨p₁, hp₁, rfl⟩ := hlift x; obtain ⟨p₂, hp₂, rfl⟩ := hlift y'
    rw [← same_orbit_leftParabolicFiber_iff i k v p₁ p₂ hp₁ hp₂]
    let q₁ : minimalParabolic n K k' := ⟨(TauCeti.permutationGL (k := K) (iCycle i))⁻¹ * p₁.1 *
      TauCeti.permutationGL (k := K) (iCycle i), leftParabolicLineStab_le_shiftedParabolic hk hp₁⟩
    let q₂ : minimalParabolic n K k' := ⟨(TauCeti.permutationGL (k := K) (iCycle i))⁻¹ * p₂.1 *
      TauCeti.permutationGL (k := K) (iCycle i), leftParabolicLineStab_le_shiftedParabolic hk hp₂⟩
    have hq₁_eq : minimalParabolicToGL2 n K k' q₁ = minimalParabolicToGL2 n K k p₁ :=
      hconj_GL2 p₁.1 hp₁
    have hq₂_eq : minimalParabolicToGL2 n K k' q₂ = minimalParabolicToGL2 n K k p₂ :=
      hconj_GL2 p₂.1 hp₂
    rw [← same_orbit_parabolicFiber_iff (TauCeti.upperTriangularGroup (Fin n) K) k v⁻¹ p₁ p₂,
      ← hq₁_eq, ← hq₂_eq, ← same_orbit_parabolicFiber_iff (TauCeti.upperTriangularGroup (Fin n) K)
        k' (v⁻¹ * TauCeti.permutationGL (k := K) (iCycle i)) q₁ q₂]
    have hinvB (g₁ g₂ : GL (Fin n) K) :
        (Quotient.mk'' (g₁ • stdCompleteFlag K n) :
          MulAction.orbitRel.Quotient (TauCeti.upperTriangularGroup (Fin n) K) _) =
        Quotient.mk'' (g₂ • stdCompleteFlag K n) ↔
        (Quotient.mk'' (g₁⁻¹ • stdCompleteFlag K n) :
          MulAction.orbitRel.Quotient (TauCeti.upperTriangularGroup (Fin n) K) _) =
        Quotient.mk'' (g₂⁻¹ • stdCompleteFlag K n) := by
      have hiff (a b : GL (Fin n) K) :
          (Quotient.mk'' (a • stdCompleteFlag K n) :
            MulAction.orbitRel.Quotient (TauCeti.upperTriangularGroup (Fin n) K) _) =
          Quotient.mk'' (b • stdCompleteFlag K n) ↔
          ∃ c₁ ∈ TauCeti.upperTriangularGroup (Fin n) K,
            ∃ c₂ ∈ TauCeti.upperTriangularGroup (Fin n) K, a = c₁ * b * c₂ := by
        constructor
        · intro h; obtain ⟨c₁, hc₁⟩ := Quotient.exact' h
          change c₁.1 • (b • stdCompleteFlag K n) = a • stdCompleteFlag K n at hc₁
          have hc₂ : (c₁.1 * b)⁻¹ * a ∈ TauCeti.upperTriangularGroup (Fin n) K := by
            have hmem : (c₁.1 * b)⁻¹ * a ∈
                MulAction.stabilizer (GL (Fin n) K) (stdCompleteFlag K n) := by
              rw [MulAction.mem_stabilizer_iff, mul_smul, ← hc₁, ← mul_smul c₁.1, inv_smul_smul]
            rwa [stabilizer_stdCompleteFlag K n] at hmem
          exact ⟨c₁.1, c₁.2, _, hc₂, by group⟩
        · rintro ⟨c₁, hc₁, c₂, hc₂, rfl⟩
          have hc₂fix : c₂ • stdCompleteFlag K n = stdCompleteFlag K n :=
            MulAction.mem_stabilizer_iff.1 ((stabilizer_stdCompleteFlag K n).symm ▸ hc₂)
          exact Quotient.sound' ⟨⟨c₁, hc₁⟩,
            by dsimp only; rw [Subgroup.smul_def, mul_smul, mul_smul, hc₂fix]⟩
      rw [hiff, hiff]
      exact ⟨fun ⟨c₁, hc₁, c₂, hc₂, h⟩ ↦ ⟨c₂⁻¹, inv_mem hc₂, c₁⁻¹, inv_mem hc₁,
          by rw [h, _root_.mul_inv_rev, _root_.mul_inv_rev]; group⟩,
        fun ⟨c₁, hc₁, c₂, hc₂, h⟩ ↦ ⟨c₂⁻¹, inv_mem hc₂, c₁⁻¹, inv_mem hc₁,
          by rw [← inv_inv g₁, h, _root_.mul_inv_rev, _root_.mul_inv_rev, inv_inv]; group⟩⟩
    have hB_equiv : (Quotient.mk'' (p₁.1⁻¹ • (v • stdCompleteFlag K n)) :
        MulAction.orbitRel.Quotient (TauCeti.upperTriangularGroup (Fin n) K) _) =
        Quotient.mk'' (p₂.1⁻¹ • (v • stdCompleteFlag K n)) ↔
      (Quotient.mk'' ((v⁻¹ * p₁.1) • stdCompleteFlag K n) :
        MulAction.orbitRel.Quotient (TauCeti.upperTriangularGroup (Fin n) K) _) =
        Quotient.mk'' ((v⁻¹ * p₂.1) • stdCompleteFlag K n) := by
      rw [← mul_smul, ← mul_smul, hinvB]; simp only [_root_.mul_inv_rev, inv_inv]
    have hBi_equiv : (Quotient.mk'' (p₁.1⁻¹ • (v • stdCompleteFlag K n)) :
        MulAction.orbitRel.Quotient (shiftedBorel K i) _) =
        Quotient.mk'' (p₂.1⁻¹ • (v • stdCompleteFlag K n)) ↔
      (Quotient.mk'' ((v⁻¹ * TauCeti.permutationGL (k := K) (iCycle i) * q₁.1) •
          stdCompleteFlag K n) :
        MulAction.orbitRel.Quotient (TauCeti.upperTriangularGroup (Fin n) K) _) =
        Quotient.mk'' ((v⁻¹ * TauCeti.permutationGL (k := K) (iCycle i) * q₂.1) •
          stdCompleteFlag K n) := by
      have hBi_to_B (F₁ F₂ : CompleteFlag K n (Fin n → K)) :
          (Quotient.mk'' F₁ : MulAction.orbitRel.Quotient (shiftedBorel K i) _) =
            Quotient.mk'' F₂ ↔
          (Quotient.mk'' ((TauCeti.permutationGL (k := K) (iCycle i))⁻¹ • F₁) :
            MulAction.orbitRel.Quotient (TauCeti.upperTriangularGroup (Fin n) K) _) =
            Quotient.mk'' ((TauCeti.permutationGL (k := K) (iCycle i))⁻¹ • F₂) := by
        constructor <;> intro h
        · obtain ⟨b, hb⟩ := Quotient.exact' h
          have hb_mem : b.1 ∈ (TauCeti.upperTriangularGroup (Fin n) K).map
              (MulAut.conj (TauCeti.permutationGL (k := K) (iCycle i))).toMonoidHom := by
            rw [← shiftedBorel_eq_map_conj]; exact b.2
          obtain ⟨b₀, hb₀, hconj⟩ := Subgroup.mem_map.1 hb_mem
          refine Quotient.sound' ⟨⟨b₀, hb₀⟩, ?_⟩
          dsimp only
          have hb' : b.1 • F₂ = F₁ := hb
          rw [Subgroup.smul_def, ← hb', ← hconj, MulEquiv.coe_toMonoidHom,
            MulAut.conj_apply, ← mul_smul, ← mul_smul]
          dsimp only
          congr 1; group
        · obtain ⟨b₀, hb₀⟩ := Quotient.exact' h
          have hb_mem : TauCeti.permutationGL (k := K) (iCycle i) * b₀.1 *
              (TauCeti.permutationGL (k := K) (iCycle i))⁻¹ ∈ shiftedBorel K i := by
            rw [shiftedBorel_eq_map_conj]; exact Subgroup.mem_map.2 ⟨b₀.1, b₀.2, rfl⟩
          refine Quotient.sound' ⟨⟨_, hb_mem⟩, ?_⟩
          dsimp only; rw [Subgroup.smul_def]
          have hb₀' : b₀.1 • ((TauCeti.permutationGL (k := K) (iCycle i))⁻¹ • F₂) =
              (TauCeti.permutationGL (k := K) (iCycle i))⁻¹ • F₁ := hb₀
          rw [mul_smul, mul_smul, hb₀', smul_inv_smul]
      rw [hBi_to_B, ← mul_smul, ← mul_smul, ← mul_smul, ← mul_smul, hinvB]
      have hsimp (p : minimalParabolic n K k) :
          ((TauCeti.permutationGL (k := K) (iCycle i))⁻¹ * p.1⁻¹ * v)⁻¹ =
            v⁻¹ * TauCeti.permutationGL (k := K) (iCycle i) *
              ((TauCeti.permutationGL (k := K) (iCycle i))⁻¹ * p.1 *
                TauCeti.permutationGL (k := K) (iCycle i)) := by group
      rw [hsimp p₁, hsimp p₂]
    rw [← hB_equiv, ← hBi_equiv]
    constructor
    · intro h
      have hmem : p₁.1⁻¹ • (v • stdCompleteFlag K n) ∈
          MulAction.orbit (TauCeti.upperTriangularGroup (Fin n) K)
            (p₂.1⁻¹ • (v • stdCompleteFlag K n)) ∩
          MulAction.orbit (shiftedBorel K i) (p₂.1⁻¹ • (v • stdCompleteFlag K n)) := by
        rw [← stabOrbit_eq_borelOrbit_inter_shiftedBorelOrbit K i]
        exact Quotient.exact' h
      exact ⟨Quotient.sound' hmem.1, Quotient.sound' hmem.2⟩
    · rintro ⟨h1, h2⟩
      have hmem : p₁.1⁻¹ • (v • stdCompleteFlag K n) ∈
          MulAction.orbit (borelLineStab K i) (p₂.1⁻¹ • (v • stdCompleteFlag K n)) := by
        rw [stabOrbit_eq_borelOrbit_inter_shiftedBorelOrbit K i]
        exact ⟨Quotient.exact' h1, Quotient.exact' h2⟩
      exact Quotient.sound' hmem
  have hHB_rt : (w⁻¹ ⟨k.val, by omega⟩ < w⁻¹ ⟨k.val + 1, by omega⟩ →
        HasGL2RootType HB .complexStable) ∧
      (w⁻¹ ⟨k.val + 1, by omega⟩ < w⁻¹ ⟨k.val, by omega⟩ →
        HasGL2RootType HB .complexUnstable) := by
    obtain ⟨b, hb⟩ := MulAction.mem_orbit_iff.1
      (shareshianMap_mem_borelOrbit K i (v • stdCompleteFlag K n))
    have hc : (b.1 * TauCeti.permutationGL (k := K) w)⁻¹ * v ∈
        TauCeti.upperTriangularGroup (Fin n) K := by
      have hb' : b.1 • (TauCeti.permutationGL (k := K) w • stdCompleteFlag K n) =
          v • stdCompleteFlag K n := hb
      have hmem : (b.1 * TauCeti.permutationGL (k := K) w)⁻¹ * v ∈
          MulAction.stabilizer (GL (Fin n) K) (stdCompleteFlag K n) := by
        rw [MulAction.mem_stabilizer_iff, mul_smul, ← hb', ← mul_smul b.1, inv_smul_smul]
      rwa [stabilizer_stdCompleteFlag K n] at hmem
    set c := (b.1 * TauCeti.permutationGL (k := K) w)⁻¹ * v
    have hvinv : v⁻¹ • stdCompleteFlag K n = c⁻¹ • (TauCeti.permutationGL (k := K) w⁻¹ •
        stdCompleteFlag K n) := by
      have hvinv_eq : v⁻¹ = c⁻¹ * TauCeti.permutationGL (k := K) w⁻¹ * b.1⁻¹ := by
        have h1 : v = b.1 * TauCeti.permutationGL (k := K) w * c := by dsimp only [c]; group
        rw [h1, _root_.mul_inv_rev, _root_.mul_inv_rev, map_inv]; group
      have hb_fix : b.1⁻¹ • stdCompleteFlag K n = stdCompleteFlag K n :=
        MulAction.mem_stabilizer_iff.1 ((stabilizer_stdCompleteFlag K n).symm ▸ inv_mem b.2)
      rw [hvinv_eq, mul_smul (c⁻¹ * TauCeti.permutationGL (k := K) w⁻¹) b.1⁻¹, hb_fix, mul_smul]
    refine ⟨fun hlt ↦ ?_, fun hgt ↦ ?_⟩
    · have hrt := (borel_hasRootType_complexStable_iff (K := K) w⁻¹ k).2 hlt
      have hrt' := (hasRootType_orbit_invariant (inv_mem hc) .complexStable).2 hrt
      rw [← hvinv] at hrt'; exact hrt' v⁻¹ rfl
    · have hrt := (borel_hasRootType_complexUnstable_iff (K := K) w⁻¹ k).2 hgt
      have hrt' := (hasRootType_orbit_invariant (inv_mem hc) .complexUnstable).2 hrt
      rw [← hvinv] at hrt'; exact hrt' v⁻¹ rfl
  have hHBi_rt : (y⁻¹ ⟨k'.val, by omega⟩ < y⁻¹ ⟨k'.val + 1, by omega⟩ →
        HasGL2RootType HBi .complexStable) ∧
      (y⁻¹ ⟨k'.val + 1, by omega⟩ < y⁻¹ ⟨k'.val, by omega⟩ →
        HasGL2RootType HBi .complexUnstable) := by
    have hFBi : v • stdCompleteFlag K n ∈ MulAction.orbit (shiftedBorel K i)
        (TauCeti.permutationGL (k := K) (iCycle i * y) • stdCompleteFlag K n) := by
      have h1 := shareshianMap_mem_shiftedBorelOrbit K i (v • stdCompleteFlag K n)
      rw [shiftedStdFlag_def, ← mul_smul, ← map_mul] at h1
      simpa only [y, u, show iCycle i * ((iCycle i)⁻¹ * u * iCycle i) = u * iCycle i by group]
        using h1
    obtain ⟨b, hb⟩ := MulAction.mem_orbit_iff.1 hFBi
    have hb_mem : b.1 ∈ (TauCeti.upperTriangularGroup (Fin n) K).map
        (MulAut.conj (TauCeti.permutationGL (k := K) (iCycle i))).toMonoidHom := by
      rw [← shiftedBorel_eq_map_conj]; exact b.2
    obtain ⟨b₀, hb₀, hconj⟩ := Subgroup.mem_map.1 hb_mem
    have hpull : b₀ • (TauCeti.permutationGL (k := K) y • stdCompleteFlag K n) =
        ((TauCeti.permutationGL (k := K) (iCycle i))⁻¹ * v) • stdCompleteFlag K n := by
      rw [mul_smul, ← hb, Subgroup.smul_def, ← hconj, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
        map_mul (TauCeti.permutationGL (k := K)) (iCycle i) y,
        ← mul_smul, ← mul_smul, ← mul_smul]; congr 1; group
    have hc : (b₀ * TauCeti.permutationGL (k := K) y)⁻¹ *
        ((TauCeti.permutationGL (k := K) (iCycle i))⁻¹ * v) ∈
        TauCeti.upperTriangularGroup (Fin n) K := by
      have hmem : (b₀ * TauCeti.permutationGL (k := K) y)⁻¹ *
          ((TauCeti.permutationGL (k := K) (iCycle i))⁻¹ * v) ∈
          MulAction.stabilizer (GL (Fin n) K) (stdCompleteFlag K n) := by
        rw [MulAction.mem_stabilizer_iff, mul_smul, ← hpull, ← mul_smul b₀, inv_smul_smul]
      rwa [stabilizer_stdCompleteFlag K n] at hmem
    set c := (b₀ * TauCeti.permutationGL (k := K) y)⁻¹ *
      ((TauCeti.permutationGL (k := K) (iCycle i))⁻¹ * v)
    have hvinv : (v⁻¹ * TauCeti.permutationGL (k := K) (iCycle i)) • stdCompleteFlag K n =
        c⁻¹ • (TauCeti.permutationGL (k := K) y⁻¹ • stdCompleteFlag K n) := by
      have h1 : v⁻¹ * TauCeti.permutationGL (k := K) (iCycle i) =
          c⁻¹ * TauCeti.permutationGL (k := K) y⁻¹ * b₀⁻¹ := by
        have h2 : (TauCeti.permutationGL (k := K) (iCycle i))⁻¹ * v =
            b₀ * TauCeti.permutationGL (k := K) y * c := by dsimp only [c]; group
        calc v⁻¹ * TauCeti.permutationGL (k := K) (iCycle i)
            = (((TauCeti.permutationGL (k := K) (iCycle i))⁻¹ * v)⁻¹) := by group
          _ = (b₀ * TauCeti.permutationGL (k := K) y * c)⁻¹ := by rw [h2]
          _ = c⁻¹ * (TauCeti.permutationGL (k := K) y)⁻¹ * b₀⁻¹ := by group
          _ = c⁻¹ * TauCeti.permutationGL (k := K) y⁻¹ * b₀⁻¹ := by rw [map_inv]
      have hb_fix : b₀⁻¹ • stdCompleteFlag K n = stdCompleteFlag K n :=
        MulAction.mem_stabilizer_iff.1 ((stabilizer_stdCompleteFlag K n).symm ▸ inv_mem hb₀)
      rw [h1, mul_smul (c⁻¹ * TauCeti.permutationGL (k := K) y⁻¹) b₀⁻¹, hb_fix, mul_smul]
    refine ⟨fun hlt ↦ ?_, fun hgt ↦ ?_⟩
    · have hrt := (borel_hasRootType_complexStable_iff (K := K) y⁻¹ k').2 hlt
      have hrt' := (hasRootType_orbit_invariant (inv_mem hc) .complexStable).2 hrt
      rw [← hvinv] at hrt'; exact hrt' (v⁻¹ * TauCeti.permutationGL (k := K) (iCycle i)) rfl
    · have hrt := (borel_hasRootType_complexUnstable_iff (K := K) y⁻¹ k').2 hgt
      have hrt' := (hasRootType_orbit_invariant (inv_mem hc) .complexUnstable).2 hrt
      rw [← hvinv] at hrt'; exact hrt' (v⁻¹ * TauCeti.permutationGL (k := K) (iCycle i)) rfl
  have hcl := hasGL2RootType_of_orbit_inter hH_le_B hH_le_Bi horb
  have hcases :
      (w⁻¹ ⟨k.val, by omega⟩ < w⁻¹ ⟨k.val + 1, by omega⟩ ∧
          y⁻¹ ⟨k'.val, by omega⟩ < y⁻¹ ⟨k'.val + 1, by omega⟩ →
        HasGL2RootType H .complexStable) ∧
      (((w⁻¹ ⟨k.val, by omega⟩ < w⁻¹ ⟨k.val + 1, by omega⟩ ∧
            y⁻¹ ⟨k'.val + 1, by omega⟩ < y⁻¹ ⟨k'.val, by omega⟩) ∨
          (w⁻¹ ⟨k.val + 1, by omega⟩ < w⁻¹ ⟨k.val, by omega⟩ ∧
            y⁻¹ ⟨k'.val, by omega⟩ < y⁻¹ ⟨k'.val + 1, by omega⟩)) →
        HasGL2RootType H .noncompactImaginary) ∧
      (w⁻¹ ⟨k.val + 1, by omega⟩ < w⁻¹ ⟨k.val, by omega⟩ ∧
          y⁻¹ ⟨k'.val + 1, by omega⟩ < y⁻¹ ⟨k'.val, by omega⟩ →
        HasGL2RootType H .real ∨ HasGL2RootType H .complexUnstable) :=
    ⟨fun ⟨hw, hy⟩ ↦ hcl.1 (hHB_rt.1 hw) (hHBi_rt.1 hy),
     fun h ↦ h.elim (fun ⟨hw, hy⟩ ↦ hcl.2.1 (hHB_rt.1 hw) (hHBi_rt.2 hy))
       (fun ⟨hw, hy⟩ ↦ hcl.2.2.1 (hHB_rt.2 hw) (hHBi_rt.1 hy)),
     fun ⟨hw, hy⟩ ↦ hcl.2.2.2 (hHB_rt.2 hw) (hHBi_rt.2 hy)⟩
  simp_rw [hHL_iff]
  have hklt : (⟨k.val, by omega⟩ : Fin n) < ⟨k.val + 1, by omega⟩ :=
    Fin.lt_def.2 (Nat.lt_succ_self k.val)
  have hk'lt : (⟨k'.val, by omega⟩ : Fin n) < ⟨k'.val + 1, by omega⟩ :=
    Fin.lt_def.2 (Nat.lt_succ_self k'.val)
  refine ⟨⟨fun h ↦ ?_, hcases.1⟩, ⟨fun h ↦ ?_, hcases.2.1⟩, ⟨fun h ↦ ?_, hcases.2.2⟩⟩
  · rcases lt_or_gt_of_ne (w⁻¹.injective.ne hklt.ne) with hw | hw <;>
    rcases lt_or_gt_of_ne (y⁻¹.injective.ne hk'lt.ne) with hy | hy
    · exact ⟨hw, hy⟩
    · exact absurd (hasGL2RootType_disjoint h (hcases.2.1 (Or.inl ⟨hw, hy⟩))) (by decide)
    · exact absurd (hasGL2RootType_disjoint h (hcases.2.1 (Or.inr ⟨hw, hy⟩))) (by decide)
    · rcases hcases.2.2 ⟨hw, hy⟩ with hr | hcu
      · exact absurd (hasGL2RootType_disjoint h hr) (by decide)
      · exact absurd (hasGL2RootType_disjoint h hcu) (by decide)
  · rcases lt_or_gt_of_ne (w⁻¹.injective.ne hklt.ne) with hw | hw <;>
    rcases lt_or_gt_of_ne (y⁻¹.injective.ne hk'lt.ne) with hy | hy
    · exact absurd (hasGL2RootType_disjoint h (hcases.1 ⟨hw, hy⟩)) (by decide)
    · exact Or.inl ⟨hw, hy⟩
    · exact Or.inr ⟨hw, hy⟩
    · rcases hcases.2.2 ⟨hw, hy⟩ with hr | hcu
      · exact absurd (hasGL2RootType_disjoint h hr) (by decide)
      · exact absurd (hasGL2RootType_disjoint h hcu) (by decide)
  · rcases lt_or_gt_of_ne (w⁻¹.injective.ne hklt.ne) with hw | hw <;>
    rcases lt_or_gt_of_ne (y⁻¹.injective.ne hk'lt.ne) with hy | hy
    · rcases h with hr | hcu
      · exact absurd (hasGL2RootType_disjoint hr (hcases.1 ⟨hw, hy⟩)) (by decide)
      · exact absurd (hasGL2RootType_disjoint hcu (hcases.1 ⟨hw, hy⟩)) (by decide)
    · rcases h with hr | hcu
      · exact absurd (hasGL2RootType_disjoint hr (hcases.2.1 (Or.inl ⟨hw, hy⟩))) (by decide)
      · exact absurd (hasGL2RootType_disjoint hcu (hcases.2.1 (Or.inl ⟨hw, hy⟩))) (by decide)
    · rcases h with hr | hcu
      · exact absurd (hasGL2RootType_disjoint hr (hcases.2.1 (Or.inr ⟨hw, hy⟩))) (by decide)
      · exact absurd (hasGL2RootType_disjoint hcu (hcases.2.1 (Or.inr ⟨hw, hy⟩))) (by decide)
    · exact ⟨hw, hy⟩

/-- Unified root-type predicate for $\alpha \in \mathfrak{S}_i \amalg \Pi_{\mathfrak{g}}$
(`Definition \label{d:leftandright}`, `Theorem \label{thm:intertwine}`(1)--(3)):
evaluates `HasLeftRootType i k F t` on left extra roots `.inl k` and
`HasRootType (borelLineStab K i) k F t` on right simple roots `.inr k`. -/
@[expose] def HasExtendedRootType {n : ℕ} (i : Fin n) (α : ExtendedRoot n i)
    (F : CompleteFlag K n (Fin n → K)) (t : RootType) : Prop :=
  match α with
  | .inl k => HasLeftRootType i k.1 F t
  | .inr k => HasRootType (borelLineStab K i) k F t

/-- Theorem `\label{thm:intertwine}`(1)--(3) in unified form for all
$\alpha \in \mathfrak{S}_i \amalg \Pi_{\mathfrak{g}}$: the root type of $\alpha$ for $S_i \cdot F$
is determined by whether the restricted diagonal monoid action `diagExtendedMonoidOp i α`
strictly advances the first component $w$, the second component $u^i$, or neither. -/
theorem stab_extended_rootType_trichotomy [Infinite K] (i : Fin n) (α : ExtendedRoot n i)
    (F : CompleteFlag K n (Fin n → K)) :
    let p := shareshianMap K i (Quotient.mk'' F)
    let p' := diagExtendedMonoidOp i α p
    (HasExtendedRootType i α F .complexStable ↔ p'.1 ≠ p.1 ∧ p'.2 ≠ p.2) ∧
    (HasExtendedRootType i α F .noncompactImaginary ↔
      (p'.1 ≠ p.1 ∧ p'.2 = p.2) ∨ (p'.1 = p.1 ∧ p'.2 ≠ p.2)) ∧
    ((HasExtendedRootType i α F .real ∨ HasExtendedRootType i α F .complexUnstable) ↔
      p'.1 = p.1 ∧ p'.2 = p.2) := by
  classical
  cases α with
  | inl k =>
    obtain ⟨k, hk⟩ := k
    set p := shareshianMap K i (Quotient.mk'' F)
    set y := (iCycle i)⁻¹ * p.2 * iCycle i
    set k' := extraRootToShiftedIdx k hk
    have hklt : (⟨k.val, by omega⟩ : Fin n) < ⟨k.val + 1, by omega⟩ :=
      Fin.lt_def.2 (Nat.lt_succ_self k.val)
    have hk'lt : (⟨k'.val, by omega⟩ : Fin n) < ⟨k'.val + 1, by omega⟩ :=
      Fin.lt_def.2 (Nat.lt_succ_self k'.val)
    have hw_ne : weylLeftMonoid k p.1 ≠ p.1 ↔
        p.1⁻¹ ⟨k.val, by omega⟩ < p.1⁻¹ ⟨k.val + 1, by omega⟩ := by
      rcases lt_or_gt_of_ne (p.1⁻¹.injective.ne hklt.ne) with hlt | hgt
      · rw [weylLeftMonoid_of_lt hlt]
        refine ⟨fun _ ↦ hlt, fun _ hmul ↦ ?_⟩
        have hsw := mul_right_cancel (hmul.trans (one_mul p.1).symm)
        have h0 := congrFun (congrArg DFunLike.coe hsw) ⟨k.val, by omega⟩
        rw [simpleSwap_apply_left] at h0; simp [Fin.ext_iff] at h0
      · rw [weylLeftMonoid_of_gt hgt]
        exact ⟨fun h ↦ (h rfl).elim, fun hlt ↦ (lt_asymm hlt hgt).elim⟩
    have hy_ne : shiftedWeylLeftMonoid i k' p.2 ≠ p.2 ↔
        y⁻¹ ⟨k'.val, by omega⟩ < y⁻¹ ⟨k'.val + 1, by omega⟩ := by
      rw [shiftedWeylLeftMonoid_eq_conj]
      have hconj_ne : iCycle i * weylLeftMonoid k' y * (iCycle i)⁻¹ ≠ p.2 ↔
          weylLeftMonoid k' y ≠ y := by
        refine not_iff_not.2 ⟨fun h ↦ ?_, fun h ↦ by rw [h]; dsimp only [y]; group⟩
        have h1 := congrArg (fun g ↦ (iCycle i)⁻¹ * g * iCycle i) h
        group at h1; exact h1
      rw [hconj_ne]
      rcases lt_or_gt_of_ne (y⁻¹.injective.ne hk'lt.ne) with hlt | hgt
      · rw [weylLeftMonoid_of_lt hlt]
        refine ⟨fun _ ↦ hlt, fun _ hmul ↦ ?_⟩
        have hsw := mul_right_cancel (hmul.trans (one_mul y).symm)
        have h0 := congrFun (congrArg DFunLike.coe hsw) ⟨k'.val, by omega⟩
        rw [simpleSwap_apply_left] at h0; simp [Fin.ext_iff] at h0
      · rw [weylLeftMonoid_of_gt hgt]
        exact ⟨fun h ↦ (h rfl).elim, fun hlt ↦ (lt_asymm hlt hgt).elim⟩
    have hw_eq : weylLeftMonoid k p.1 = p.1 ↔
        p.1⁻¹ ⟨k.val + 1, by omega⟩ < p.1⁻¹ ⟨k.val, by omega⟩ := by
      rw [← not_iff_not, ← ne_eq, hw_ne]
      exact ⟨fun h ↦ lt_asymm h,
        fun h ↦ (lt_or_gt_of_ne (p.1⁻¹.injective.ne hklt.ne)).resolve_right h⟩
    have hy_eq : shiftedWeylLeftMonoid i k' p.2 = p.2 ↔
        y⁻¹ ⟨k'.val + 1, by omega⟩ < y⁻¹ ⟨k'.val, by omega⟩ := by
      rw [← not_iff_not, ← ne_eq, hy_ne]
      exact ⟨fun h ↦ lt_asymm h,
        fun h ↦ (lt_or_gt_of_ne (y⁻¹.injective.ne hk'lt.ne)).resolve_right h⟩
    have htri := stab_left_rootType_trichotomy (K := K) i k hk F
    dsimp only [HasExtendedRootType] at htri ⊢; rw [diagExtendedMonoidOp_inl]
    rw [htri.1, htri.2.1, htri.2.2, hw_ne, hy_ne, hw_eq, hy_eq]
    exact ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩
  | inr k =>
    set p := shareshianMap K i (Quotient.mk'' F)
    set y := (iCycle i)⁻¹ * p.2 * iCycle i
    have hklt : (⟨k.val, by omega⟩ : Fin n) < ⟨k.val + 1, by omega⟩ :=
      Fin.lt_def.2 (Nat.lt_succ_self k.val)
    have hw_ne : weylRightMonoid k p.1 ≠ p.1 ↔
        p.1 ⟨k.val, by omega⟩ < p.1 ⟨k.val + 1, by omega⟩ := by
      rcases lt_or_gt_of_ne (p.1.injective.ne hklt.ne) with hlt | hgt
      · rw [weylRightMonoid_of_lt hlt]
        refine ⟨fun _ ↦ hlt, fun _ hmul ↦ ?_⟩
        have hsw := mul_left_cancel (hmul.trans (mul_one p.1).symm)
        have h0 := congrFun (congrArg DFunLike.coe hsw) ⟨k.val, by omega⟩
        rw [simpleSwap_apply_left] at h0; simp [Fin.ext_iff] at h0
      · rw [weylRightMonoid_of_gt hgt]
        exact ⟨fun h ↦ (h rfl).elim, fun hlt ↦ (lt_asymm hlt hgt).elim⟩
    have hy_ne : shiftedWeylRightMonoid i k p.2 ≠ p.2 ↔
        y ⟨k.val, by omega⟩ < y ⟨k.val + 1, by omega⟩ := by
      rw [shiftedWeylRightMonoid_eq_conj]
      have hconj_ne : iCycle i * weylRightMonoid k y * (iCycle i)⁻¹ ≠ p.2 ↔
          weylRightMonoid k y ≠ y := by
        refine not_iff_not.2 ⟨fun h ↦ ?_, fun h ↦ by rw [h]; dsimp only [y]; group⟩
        have h1 := congrArg (fun g ↦ (iCycle i)⁻¹ * g * iCycle i) h
        group at h1; exact h1
      rw [hconj_ne]
      rcases lt_or_gt_of_ne (y.injective.ne hklt.ne) with hlt | hgt
      · rw [weylRightMonoid_of_lt hlt]
        refine ⟨fun _ ↦ hlt, fun _ hmul ↦ ?_⟩
        have hsw := mul_left_cancel (hmul.trans (mul_one y).symm)
        have h0 := congrFun (congrArg DFunLike.coe hsw) ⟨k.val, by omega⟩
        rw [simpleSwap_apply_left] at h0; simp [Fin.ext_iff] at h0
      · rw [weylRightMonoid_of_gt hgt]
        exact ⟨fun h ↦ (h rfl).elim, fun hlt ↦ (lt_asymm hlt hgt).elim⟩
    have hw_eq : weylRightMonoid k p.1 = p.1 ↔
        p.1 ⟨k.val + 1, by omega⟩ < p.1 ⟨k.val, by omega⟩ := by
      rw [← not_iff_not, ← ne_eq, hw_ne]
      exact ⟨fun h ↦ lt_asymm h,
        fun h ↦ (lt_or_gt_of_ne (p.1.injective.ne hklt.ne)).resolve_right h⟩
    have hy_eq : shiftedWeylRightMonoid i k p.2 = p.2 ↔
        y ⟨k.val + 1, by omega⟩ < y ⟨k.val, by omega⟩ := by
      rw [← not_iff_not, ← ne_eq, hy_ne]
      exact ⟨fun h ↦ lt_asymm h, fun h ↦ (lt_or_gt_of_ne (y.injective.ne hklt.ne)).resolve_right h⟩
    dsimp only [HasExtendedRootType]; rw [diagExtendedMonoidOp_inr]
    have hcs : HasRootType (borelLineStab K i) k F .complexStable ↔
        p.1 ⟨k.val, by omega⟩ < p.1 ⟨k.val + 1, by omega⟩ ∧
          y ⟨k.val, by omega⟩ < y ⟨k.val + 1, by omega⟩ :=
      stab_right_hasRootType_complexStable_iff i k F
    have hnc : HasRootType (borelLineStab K i) k F .noncompactImaginary ↔
        (p.1 ⟨k.val, by omega⟩ < p.1 ⟨k.val + 1, by omega⟩ ∧
            y ⟨k.val + 1, by omega⟩ < y ⟨k.val, by omega⟩) ∨
          (p.1 ⟨k.val + 1, by omega⟩ < p.1 ⟨k.val, by omega⟩ ∧
            y ⟨k.val, by omega⟩ < y ⟨k.val + 1, by omega⟩) :=
      stab_right_hasRootType_noncompactImaginary_iff i k F
    have hrcu : (HasRootType (borelLineStab K i) k F .real ∨
          HasRootType (borelLineStab K i) k F .complexUnstable) ↔
        p.1 ⟨k.val + 1, by omega⟩ < p.1 ⟨k.val, by omega⟩ ∧
          y ⟨k.val + 1, by omega⟩ < y ⟨k.val, by omega⟩ :=
      stab_right_hasRootType_real_or_complexUnstable_iff i k F
    rw [hcs, hnc, hrcu, hw_ne, hy_ne, hw_eq, hy_eq]
    exact ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩

end RootTypeTrichotomy

end Papers.arxiv_2502_10912
