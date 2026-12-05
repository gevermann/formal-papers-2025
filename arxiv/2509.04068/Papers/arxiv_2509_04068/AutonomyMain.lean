module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhail Muzychuk, Christian Pech, Andrew
   Woldar, "Classification of thin Jordan schemes", arXiv:2509.04068,
   https://arxiv.org/abs/2509.04068, DOI: https://doi.org/10.5802/alco.489. Original paper
   copyright (c) 2026 Mikhail Muzychuk, Christian Pech, Andrew Woldar, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Algebra.Loop.Basic
public import PaperLib.Algebra.Loop.RingAlternative
public import PaperLib.Combinatorics.AssociationScheme.JordanAut
public import Papers.arxiv_2509_04068.RegularThinLoop

import PaperLib.Algebra.Loop.CheinRALoop
import PaperLib.Algebra.Loop.HalfHom
import PaperLib.Combinatorics.AssociationScheme.CoherentConfig
import PaperLib.Combinatorics.AssociationScheme.JordanConfig
import PaperLib.Combinatorics.AssociationScheme.Rainbow
import PaperLib.Combinatorics.AssociationScheme.RainbowFusion
import PaperLib.Combinatorics.AssociationScheme.RelCoherentConfig
import Papers.arxiv_2509_04068.AutonomyJAut
import Papers.arxiv_2509_04068.AutonomyOrbitals
import Papers.arxiv_2509_04068.RegularThinRA
import Mathlib.Data.Fintype.BigOperators

/-!
# Section 4.2: Autonomy of Regular Thin Jordan Schemes from Nonassociative RA-Loops

Formalizes Theorem (L1033) (`gen`) of Muzychuk–Pech–Woldar (*Classification of thin Jordan
schemes*, arXiv:2509.04068):

* Every thin Jordan scheme $\mathfrak{S} = (S, \hat{S})$ arising from the left-multiplication
  permutations of a finite nonassociative RA-loop $(S, \diamond)$ is autonomous (cannot be
  realized as an algebraic fusion of any coherent configuration sharing the ground set $S$).
-/

public section

open scoped Matrix
open AssociationScheme

namespace Papers.arxiv_2509_04068

section AutonomyTheorem

private lemma isThinRel_mono {X : Type*} {s t : Set (X × X)} (hst : s ⊆ t) (ht : IsThinRel t) :
    IsThinRel s := by
  rw [isThinRel_iff] at ht ⊢
  refine fun x ↦ ⟨(ht x).1.anti fun y hy ↦ hst hy, (ht x).2.anti fun y hy ↦ hst hy⟩

private lemma not_isRelCoherentConfig_hatRelSet {S : Type*} [Loop S]
    (hna : ¬ ∀ u v w : S, (u * v) * w = u * (v * w)) :
    ¬ IsRelCoherentConfig (hatRelSet S) := by
  intro hCC
  apply hna
  intro b a c
  have hnb1 : relNbhd (hatRel a) (1 : S) ∩ relNbhd (relTranspose (hatRel b)) (b * a) = {a} := by
    ext z
    simp only [Set.mem_inter_iff, mem_relNbhd_iff, mem_relTranspose_iff, mem_hatRel_iff, mul_one,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨hz, _⟩; exact hz.symm
    · rintro rfl; exact ⟨rfl, rfl⟩
  have hc1 : relInterCount (hatRel a) (hatRel b) (1 : S) (b * a) = 1 := by
    rw [relInterCount_def, hnb1, Set.ncard_singleton]
  have h1ba : ((1 : S), b * a) ∈ hatRel (b * a) := mem_hatRel_iff.mpr (mul_one (b * a))
  have hcba : relInterCount (hatRel a) (hatRel b) c ((b * a) * c) = 1 := by
    calc relInterCount (hatRel a) (hatRel b) c ((b * a) * c)
        = relIntersectionNumber (hatRel a) (hatRel b) (hatRel (b * a)) :=
          hCC.relInterCount_eq (mem_hatRelSet_iff.mpr ⟨a, rfl⟩)
            (mem_hatRelSet_iff.mpr ⟨b, rfl⟩) (mem_hatRelSet_iff.mpr ⟨b * a, rfl⟩)
            (mem_hatRel_iff.mpr rfl)
      _ = relInterCount (hatRel a) (hatRel b) (1 : S) (b * a) :=
          (hCC.relInterCount_eq (mem_hatRelSet_iff.mpr ⟨a, rfl⟩)
            (mem_hatRelSet_iff.mpr ⟨b, rfl⟩) (mem_hatRelSet_iff.mpr ⟨b * a, rfl⟩) h1ba).symm
      _ = 1 := hc1
  rw [relInterCount_def] at hcba
  have hne : (relNbhd (hatRel a) c ∩ relNbhd (relTranspose (hatRel b)) ((b * a) * c)).Nonempty :=
    Set.nonempty_of_ncard_ne_zero (by omega)
  obtain ⟨z, hz1, hz2⟩ := hne
  have hzac : a * c = z := mem_hatRel_iff.mp (mem_relNbhd_iff.mp hz1)
  have hzb : b * z = (b * a) * c :=
    mem_hatRel_iff.mp (mem_relTranspose_iff.mp (mem_relNbhd_iff.mp hz2))
  rw [← hzac] at hzb
  exact hzb.symm

private lemma algJAutGroup_eq_algTotalAutGroup_of_orbitalRelSet {Ω : Type*} [Finite Ω]
    (H : Subgroup (Equiv.Perm Ω)) (hsemi : ∀ (h : H) (x : Ω), h • x = x → h = 1)
    {C : Set (Set (Ω × Ω))} (hC : IsRelCoherentConfig C) (hC_eq : C = orbitalRelSet H Ω) :
    algJAutGroup hC.isRelJordanConfig = algTotalAutGroup hC := by
  subst hC_eq
  exact prop_L936_b H hsemi

private lemma ncard_eq_card_of_mem_orbitalRelSet {Ω : Type*}
    (H : Subgroup (Equiv.Perm Ω)) (hsemi : ∀ (h : H) (x : Ω), h • x = x → h = 1)
    {c : Set (Ω × Ω)} (hc : c ∈ orbitalRelSet H Ω) :
    c.ncard = Nat.card H := by
  rw [orbitalRelSet_def] at hc
  obtain ⟨ω, rfl⟩ := hc
  refine Quotient.inductionOn ω fun ⟨u, v⟩ ↦ ?_
  have heq : MulAction.orbitRel.Quotient.orbit
      (Quotient.mk (MulAction.orbitRel H (Ω × Ω)) (u, v)) =
      Set.range (fun h : H ↦ (h • u, h • v)) := by
    ext ⟨x, y⟩
    simp only [MulAction.orbitRel.Quotient.mem_orbit, Set.mem_range]
    constructor
    · intro horb
      obtain ⟨h, hh⟩ := Quotient.exact horb
      have hx : h • u = x := congrArg Prod.fst hh
      have hy : h • v = y := congrArg Prod.snd hh
      exact ⟨h, Prod.ext hx hy⟩
    · rintro ⟨h, hxy⟩
      refine Quotient.sound ⟨h, Prod.ext ?_ ?_⟩
      · exact (Prod.mk.inj hxy).1
      · exact (Prod.mk.inj hxy).2
  have hinj : Function.Injective (fun h : H ↦ (h • u, h • v)) := fun h₁ h₂ h12 ↦ by
    have hu : h₁ • u = h₂ • u := (Prod.mk.inj h12).1
    have h1 : (h₂⁻¹ * h₁) • u = u := by rw [mul_smul, hu, inv_smul_smul]
    exact (eq_of_inv_mul_eq_one (hsemi _ u h1)).symm
  dsimp only
  rw [heq]
  exact Set.ncard_range_of_injective hinj

private lemma ncard_hatRel {S : Type*} [Loop S] (a : S) :
    (hatRel a).ncard = Nat.card S := by
  have heq : hatRel a = Set.range (fun x : S ↦ (x, a * x)) := by
    ext ⟨x, y⟩
    simp only [mem_hatRel_iff, Set.mem_range, Prod.mk.injEq]
    constructor
    · intro h; exact ⟨x, rfl, h⟩
    · rintro ⟨x', rfl, rfl⟩; rfl
  have hinj : Function.Injective (fun x : S ↦ (x, a * x)) :=
    fun x₁ x₂ h ↦ (Prod.mk.inj h).1
  rw [heq]
  exact Set.ncard_range_of_injective hinj

private lemma isRegularRelRainbow_of_isRelCoherentConfig_of_isHomogeneous {X : Type*}
    {S : Set (Set (X × X))} (hC : IsRelCoherentConfig S) (hhom : IsHomogeneousRelRainbow S) :
    IsRegularRelRainbow S := fun s hs ↦ by
  refine ⟨relIntersectionNumber s (relTranspose s) (fullDiagRel X), fun x ↦ ?_⟩
  have heq := hC.relInterCount_eq hs (hC.isRelRainbow.relTranspose_mem hs) hhom
    (mem_fullDiagRel_iff.mpr rfl : (x, x) ∈ fullDiagRel X)
  rwa [relInterCount_def, relTranspose_relTranspose, Set.inter_self] at heq

private lemma ncard_regularRel {X : Type*} [Finite X] {s : Set (X × X)}
    (hs_ne : s.Nonempty) (hreg : IsRegularRel s) :
    Nat.card X ≤ s.ncard := by
  classical
  cases nonempty_fintype X
  obtain ⟨⟨x₀, y₀⟩, hxy₀⟩ := hs_ne
  have hv_pos : 0 < relValency s := by
    have hne_nb : (relNbhd s x₀).Nonempty := ⟨y₀, hxy₀⟩
    have h1 : 0 < (relNbhd s x₀).ncard := hne_nb.ncard_pos
    rwa [hreg.ncard_relNbhd_eq x₀] at h1
  have hcard_sum : s.ncard = relValency s * Fintype.card X := by
    have hr_card : s.ncard = (Finset.univ.filter fun p : X × X ↦ p ∈ s).card := by
      rw [← Set.ncard_coe_finset]; congr 1; ext p; simp
    have hprod : (Finset.univ.filter fun p : X × X ↦ p ∈ s).card =
        ∑ x : X, (Finset.univ.filter fun y : X ↦ (x, y) ∈ s).card := by
      simp_rw [Finset.card_filter, Fintype.sum_prod_type]
    have hterm : ∀ x : X, (Finset.univ.filter fun y : X ↦ (x, y) ∈ s).card = relValency s :=
      fun x ↦ by
        rw [← Set.ncard_coe_finset]
        convert hreg.ncard_relNbhd_eq x using 2
        ext y
        simp [mem_relNbhd_iff]
    rw [hr_card, hprod, Finset.sum_congr rfl fun x _ ↦ hterm x, Finset.sum_const,
      Finset.card_univ, smul_eq_mul, mul_comm]
  rw [hcard_sum, Nat.card_eq_fintype_card]
  exact Nat.le_mul_of_pos_left _ hv_pos

private lemma relCoherentClosure_hatRelSet_eq {S : Type*} [Loop S] [Finite S] :
    relCoherentClosure (hatRelSet S) = orbitalRelSet (rightNucleusPermSubgroup S) S := by
  classical
  cases nonempty_fintype S
  let G : Subgroup (Equiv.Perm S) :=
    Subgroup.closure (Set.range (Quasigroup.leftMulPerm (Q := S)))
  have halg : coherentClosure (relAdjMatrix ℂ '' hatRelSet S) =
      coherentClosure (relAdjMatrix ℂ '' permRelSet G) := by
    refine le_antisymm ?_ ?_
    · rw [coherentClosure_le_iff]
      rintro _ ⟨s, hs, rfl⟩
      obtain ⟨a, rfl⟩ := mem_hatRelSet_iff.mp hs
      refine subset_coherentClosure _ (Set.mem_image_of_mem _ ?_)
      rw [mem_permRelSet_iff]
      refine ⟨Quasigroup.leftMulPerm a, Subgroup.subset_closure ⟨a, rfl⟩, ?_⟩
      ext ⟨x, y⟩
      simp [mem_permRel_iff, mem_hatRel_iff]
    · let W := coherentClosure (relAdjMatrix ℂ '' hatRelSet S)
      have hG_mem : ∀ g ∈ G, relAdjMatrix ℂ (permRel g) ∈ W := by
        let Hsub : Subgroup (Equiv.Perm S) :=
          { carrier := {g : Equiv.Perm S | relAdjMatrix ℂ (permRel g) ∈ W}
            one_mem' := by
              have h1 : permRel (1 : Equiv.Perm S) = fullDiagRel S := by
                ext ⟨x, y⟩; simp [mem_permRel_iff, mem_fullDiagRel_iff]
              have hmat : relAdjMatrix ℂ (fullDiagRel S) = 1 := by
                ext x y
                by_cases h : x = y <;>
                  simp [relAdjMatrix_apply_of_mem, relAdjMatrix_apply_of_notMem, h,
                    Matrix.one_apply]
              change relAdjMatrix ℂ (permRel (1 : Equiv.Perm S)) ∈ W
              rw [h1, hmat]
              exact W.one_mem
            mul_mem' := fun {g₁ g₂} hg₁ hg₂ ↦ by
              have hmul : relAdjMatrix ℂ (permRel (g₁ * g₂)) =
                  relAdjMatrix ℂ (permRel g₂) * relAdjMatrix ℂ (permRel g₁) := by
                ext x y
                rw [Matrix.mul_apply]
                have hsum : ∑ z : S, relAdjMatrix ℂ (permRel g₂) x z *
                    relAdjMatrix ℂ (permRel g₁) z y =
                    relAdjMatrix ℂ (permRel g₂) x (g₂ x) *
                      relAdjMatrix ℂ (permRel g₁) (g₂ x) y := by
                  refine Finset.sum_eq_single (g₂ x) (fun z _ hz ↦ ?_)
                    (fun h ↦ False.elim (h (Finset.mem_univ _)))
                  rw [relAdjMatrix_apply_of_notMem fun hm ↦ hz (mem_permRel_iff.mp hm).symm,
                    zero_mul]
                rw [hsum, relAdjMatrix_apply_of_mem (mem_permRel_iff.mpr rfl), one_mul]
                by_cases h : g₁ (g₂ x) = y
                · have hL : relAdjMatrix ℂ (permRel (g₁ * g₂)) x y = 1 :=
                    relAdjMatrix_apply_of_mem (mem_permRel_iff.mpr h)
                  have hR : relAdjMatrix ℂ (permRel g₁) (g₂ x) y = 1 :=
                    relAdjMatrix_apply_of_mem (mem_permRel_iff.mpr h)
                  rw [hL, hR]
                · have hL : relAdjMatrix ℂ (permRel (g₁ * g₂)) x y = 0 :=
                    relAdjMatrix_apply_of_notMem (mem_permRel_iff.not.mpr h)
                  have hR : relAdjMatrix ℂ (permRel g₁) (g₂ x) y = 0 :=
                    relAdjMatrix_apply_of_notMem (mem_permRel_iff.not.mpr h)
                  rw [hL, hR]
              change relAdjMatrix ℂ (permRel (g₁ * g₂)) ∈ W
              rw [hmul]
              exact W.mul_mem hg₂ hg₁
            inv_mem' := fun {g} hg ↦ by
              have hinv : relAdjMatrix ℂ (permRel g⁻¹) = (relAdjMatrix ℂ (permRel g))ᵀ := by
                ext x y
                rw [Matrix.transpose_apply]
                by_cases h : g⁻¹ x = y
                · have h' : g y = x := by
                    rw [← h]
                    change (g * g⁻¹) x = x
                    rw [mul_inv_cancel, Equiv.Perm.one_apply]
                  have hL : relAdjMatrix ℂ (permRel g⁻¹) x y = 1 :=
                    relAdjMatrix_apply_of_mem (mem_permRel_iff.mpr h)
                  have hR : relAdjMatrix ℂ (permRel g) y x = 1 :=
                    relAdjMatrix_apply_of_mem (mem_permRel_iff.mpr h')
                  rw [hL, hR]
                · have h' : ¬ g y = x := fun hxy ↦ h (g.symm_apply_eq.mpr hxy.symm)
                  have hL : relAdjMatrix ℂ (permRel g⁻¹) x y = 0 :=
                    relAdjMatrix_apply_of_notMem (mem_permRel_iff.not.mpr h)
                  have hR : relAdjMatrix ℂ (permRel g) y x = 0 :=
                    relAdjMatrix_apply_of_notMem (mem_permRel_iff.not.mpr h')
                  rw [hL, hR]
              change relAdjMatrix ℂ (permRel g⁻¹) ∈ W
              rw [hinv]
              exact W.transpose_mem hg }
        have hle : G ≤ Hsub := (Subgroup.closure_le (K := Hsub)).mpr (fun g ⟨a, ha⟩ ↦ by
          subst ha
          change relAdjMatrix ℂ (permRel (Quasigroup.leftMulPerm a)) ∈ W
          refine subset_coherentClosure _
            (Set.mem_image_of_mem _ (mem_hatRelSet_iff.mpr ⟨a, ?_⟩))
          ext ⟨u, v⟩
          simp [mem_hatRel_iff, mem_permRel_iff])
        exact fun g hg ↦ hle hg
      rw [coherentClosure_le_iff]
      rintro _ ⟨s, hs, rfl⟩
      obtain ⟨g, hg, rfl⟩ := mem_permRelSet_iff.mp hs
      exact hG_mem g hg
  have hcl : relCoherentClosure (hatRelSet S) = relCoherentClosure (permRelSet G) := by
    rw [relCoherentClosure_eq_relSet, relCoherentClosure_eq_relSet, halg]
  have _ : MulAction.IsPretransitive G S := isPretransitive_closure_leftMulPerm S
  rw [hcl, prop_L894 G, (prop_L911 S).1]

/-- **Theorem (L1033)** (`gen`): Let $(S, \diamond)$ be a finite nonassociative RA-loop. Then the
corresponding regular thin Jordan scheme $\mathfrak{S} = (S, \hat{S})$ is autonomous (not an
algebraic fusion of any coherent configuration on $S$). -/
theorem thm_L1033 {S : Type*} [Loop S] [Finite S] (hRA : Loop.IsRALoop S)
    (hna : ¬ ∀ u v w : S, (u * v) * w = u * (v * w)) :
    IsAutonomous (hatRelSet S) := by
  have hJ : IsThinRelJordanScheme (hatRelSet S) := thm_L697.mpr hRA
  have hRain : IsRelRainbow (hatRelSet S) := hJ.1.1.isRelRainbow
  rw [isAutonomous_def]
  refine ⟨hJ.1.1, fun hNA ↦ ?_⟩
  rw [isNonAutonomous_def] at hNA
  obtain ⟨_, C, hC, Φ, hEq⟩ := hNA
  have hC_thin : IsThinRelRainbow C := by
    intro c hc
    have hc_mem_fus : algFusionRel Φ ⟨c, hc⟩ ∈ hatRelSet S := by
      rw [hEq]
      exact ⟨⟨c, hc⟩, rfl⟩
    obtain ⟨a, ha⟩ := mem_hatRelSet_iff.mp hc_mem_fus
    have hsub : c ⊆ hatRel a := by
      rw [ha]
      intro p hp
      exact (mem_algFusionRel_iff Φ).mpr ⟨1, Φ.one_mem, hp⟩
    exact isThinRel_mono hsub (isRegular_isThin_hatRelSet.2 (hatRel a)
      (mem_hatRelSet_iff.mpr ⟨a, rfl⟩))
  obtain ⟨H, hsemi, hC_orb⟩ := hC.exists_semiregular_orbitalRelSet hC_thin
  have hC_card : ∀ c ∈ C, c.ncard = Nat.card H := fun c hc ↦
    ncard_eq_card_of_mem_orbitalRelSet H hsemi (hC_orb ▸ hc)
  have hjaut_eq : algJAutGroup hC.isRelJordanConfig = algTotalAutGroup hC :=
    algJAutGroup_eq_algTotalAutGroup_of_orbitalRelSet H hsemi hC hC_orb
  have hΦ_tot : ∀ φ ∈ Φ, φ.1 ∈ algTotalAutGroup hC := fun φ _ ↦ hjaut_eq ▸ φ.2
  have hnot_hatCC : ¬ IsRelCoherentConfig (hatRelSet S) := not_isRelCoherentConfig_hatRelSet hna
  have hnot_aaut : ∃ φ ∈ Φ, φ.1 ∉ algAutGroup hC := by
    by_contra! hle
    exact hnot_hatCC (hEq ▸ algFusion_isRelCoherentConfig_of_le_algAutGroup hC Φ hle)
  let Φ₀ : Subgroup Φ :=
    { carrier := {φ : Φ | φ.1.1 ∈ algAutGroup hC}
      one_mem' := (algAutGroup hC).one_mem
      mul_mem' := fun ha hb ↦ (algAutGroup hC).mul_mem ha hb
      inv_mem' := fun ha ↦ (algAutGroup hC).inv_mem ha }
  let Φ₀' : Subgroup (algJAutGroup hC.isRelJordanConfig) := Φ₀.map Φ.subtype
  have hΦ₀'_le_aaut : ∀ φ ∈ Φ₀', φ.1 ∈ algAutGroup hC := by
    rintro φ ⟨⟨ψ, hψ⟩, hψ0, rfl⟩
    exact hψ0
  have hΦ₀'_le_Φ : Φ₀' ≤ Φ := by
    rintro φ ⟨⟨ψ, hψ⟩, _, rfl⟩
    exact hψ
  let C₀ : Set (Set (S × S)) := algFusion Φ₀'
  have hC₀ : IsRelCoherentConfig C₀ := algFusion_isRelCoherentConfig_of_le_algAutGroup hC Φ₀'
    hΦ₀'_le_aaut
  have hfus_hat_C₀ : IsFusion (hatRelSet S) C₀ := by
    rw [isFusion_iff_forall_subset hRain hC₀.isRelRainbow]
    rintro _ ⟨c, rfl⟩
    refine ⟨algFusionRel Φ c, hEq ▸ ⟨c, rfl⟩, fun p hp ↦ ?_⟩
    rw [mem_algFusionRel_iff] at hp ⊢
    obtain ⟨φ, hφ, hp⟩ := hp
    exact ⟨φ, hΦ₀'_le_Φ hφ, hp⟩
  have hne_hat_C₀ : hatRelSet S ≠ C₀ := fun heq ↦ hnot_hatCC (heq ▸ hC₀)
  obtain ⟨φ₁, hφ₁_mem, hφ₁_not⟩ := hnot_aaut
  let τ : algJAutGroup hC.isRelJordanConfig :=
    ⟨relTransposePerm hC.isRelRainbow, relTransposePerm_mem_algJAutGroup hC.isRelJordanConfig⟩
  have hτ_cen : ∀ g : algJAutGroup hC.isRelJordanConfig, τ * g = g * τ := fun g ↦
    (Subgroup.mem_center_iff.mp
      (relTransposePerm_mem_center_algJAutGroup hC.isRelJordanConfig) g).symm
  have hττ : τ * τ = 1 := Subtype.ext (relTransposePerm_mul_self hC.isRelRainbow)
  have hφ₁_tau : (τ * φ₁).1 ∈ algAutGroup hC :=
    ((mem_algTotalAutGroup_iff hC).mp (hΦ_tot φ₁ hφ₁_mem)).resolve_left hφ₁_not
  have hinv_tau : τ⁻¹ = τ := inv_eq_of_mul_eq_one_left hττ
  have htau_inv_comm : ∀ g : algJAutGroup hC.isRelJordanConfig, τ * g⁻¹ = g⁻¹ * τ := fun g ↦ by
    have h1 := congrArg (fun x ↦ x⁻¹) (hτ_cen g)
    simpa [mul_inv_rev, hinv_tau] using h1.symm
  have hsplit_perm : ∀ ψ ∈ Φ, ψ ∈ Φ₀' ∨ ψ * φ₁⁻¹ ∈ Φ₀' := by
    intro ψ hψ
    by_cases hψa : ψ.1 ∈ algAutGroup hC
    · exact Or.inl ⟨⟨ψ, hψ⟩, hψa, rfl⟩
    · right
      have hψ_tau : (τ * ψ).1 ∈ algAutGroup hC :=
        ((mem_algTotalAutGroup_iff hC).mp (hΦ_tot ψ hψ)).resolve_left hψa
      have hmul_eq : ψ * φ₁⁻¹ = τ * ψ * (τ * φ₁)⁻¹ := by
        calc ψ * φ₁⁻¹ = ψ * 1 * φ₁⁻¹ := by rw [mul_one]
          _ = ψ * (τ * τ) * φ₁⁻¹ := by rw [hττ]
          _ = (ψ * τ) * (τ * φ₁⁻¹) := by simp [mul_assoc]
          _ = (τ * ψ) * (φ₁⁻¹ * τ) := by rw [hτ_cen ψ, htau_inv_comm φ₁]
          _ = (τ * ψ) * (τ * φ₁)⁻¹ := by rw [mul_inv_rev, hinv_tau]
      have haaut : (ψ * φ₁⁻¹).1 ∈ algAutGroup hC := by
        rw [hmul_eq]
        exact (algAutGroup hC).mul_mem hψ_tau ((algAutGroup hC).inv_mem hφ₁_tau)
      exact ⟨⟨ψ * φ₁⁻¹, Φ.mul_mem hψ (Φ.inv_mem hφ₁_mem)⟩, haaut, rfl⟩
  have hconj_Φ₀' : ∀ ψ ∈ Φ₀', φ₁ * ψ * φ₁⁻¹ ∈ Φ₀' := by
    rintro ψ ⟨⟨ψ₀, hψ₀⟩, hψ₀a, rfl⟩
    have hmul : φ₁ * ψ₀ * φ₁⁻¹ = (τ * φ₁) * ψ₀ * (τ * φ₁)⁻¹ := by
      calc φ₁ * ψ₀ * φ₁⁻¹ = φ₁ * 1 * ψ₀ * 1 * φ₁⁻¹ := by simp
        _ = φ₁ * (τ * τ) * ψ₀ * (τ * τ) * φ₁⁻¹ := by rw [hττ]
        _ = (φ₁ * τ) * (τ * ψ₀ * τ) * (τ * φ₁⁻¹) := by simp [mul_assoc]
        _ = (τ * φ₁) * (ψ₀ * (τ * τ)) * (φ₁⁻¹ * τ) := by
            rw [hτ_cen φ₁, hτ_cen ψ₀, htau_inv_comm φ₁, mul_assoc ψ₀ τ τ]
        _ = (τ * φ₁) * ψ₀ * (τ * φ₁)⁻¹ := by
            rw [hττ, mul_one, mul_inv_rev, hinv_tau]
    refine ⟨⟨φ₁ * ψ₀ * φ₁⁻¹, Φ.mul_mem (Φ.mul_mem hφ₁_mem hψ₀) (Φ.inv_mem hφ₁_mem)⟩, ?_, rfl⟩
    change (φ₁ * ψ₀ * φ₁⁻¹).1 ∈ algAutGroup hC
    rw [hmul]
    exact (algAutGroup hC).mul_mem ((algAutGroup hC).mul_mem hφ₁_tau hψ₀a)
      ((algAutGroup hC).inv_mem hφ₁_tau)
  have hconj_inv_Φ₀' : ∀ ψ ∈ Φ₀', φ₁⁻¹ * ψ * φ₁ ∈ Φ₀' := by
    rintro ψ ⟨⟨ψ₀, hψ₀⟩, hψ₀a, rfl⟩
    have hmul : φ₁⁻¹ * ψ₀ * φ₁ = (τ * φ₁)⁻¹ * ψ₀ * (τ * φ₁) := by
      calc φ₁⁻¹ * ψ₀ * φ₁ = φ₁⁻¹ * 1 * ψ₀ * 1 * φ₁ := by simp
        _ = φ₁⁻¹ * (τ * τ) * ψ₀ * (τ * τ) * φ₁ := by rw [hττ]
        _ = (φ₁⁻¹ * τ) * (τ * ψ₀ * τ) * (τ * φ₁) := by simp [mul_assoc]
        _ = (τ * φ₁⁻¹) * (ψ₀ * (τ * τ)) * (τ * φ₁) := by
            rw [← htau_inv_comm φ₁, hτ_cen ψ₀, mul_assoc ψ₀ τ τ]
        _ = (τ * φ₁)⁻¹ * ψ₀ * (τ * φ₁) := by
            rw [hττ, mul_one, mul_inv_rev, hinv_tau, htau_inv_comm φ₁]
    refine ⟨⟨φ₁⁻¹ * ψ₀ * φ₁, Φ.mul_mem (Φ.mul_mem (Φ.inv_mem hφ₁_mem) hψ₀) hφ₁_mem⟩, ?_, rfl⟩
    change (φ₁⁻¹ * ψ₀ * φ₁).1 ∈ algAutGroup hC
    rw [hmul]
    exact (algAutGroup hC).mul_mem
      ((algAutGroup hC).mul_mem ((algAutGroup hC).inv_mem hφ₁_tau) hψ₀a) hφ₁_tau
  have hfus_union : ∀ c : C,
      algFusionRel Φ c = algFusionRel Φ₀' c ∪ algFusionRel Φ₀' (φ₁.1 c) := by
    intro c
    ext p
    simp only [Set.mem_union, mem_algFusionRel_iff]
    constructor
    · rintro ⟨ψ, hψ, hp⟩
      rcases hsplit_perm ψ hψ with h0 | h1
      · exact Or.inl ⟨ψ, h0, hp⟩
      · refine Or.inr ⟨ψ * φ₁⁻¹, h1, ?_⟩
        simpa [Equiv.Perm.mul_apply] using hp
    · rintro (⟨ψ, hψ, hp⟩ | ⟨ψ, hψ, hp⟩)
      · exact ⟨ψ, hΦ₀'_le_Φ hψ, hp⟩
      · exact ⟨ψ * φ₁, Φ.mul_mem (hΦ₀'_le_Φ hψ) hφ₁_mem, hp⟩
  have hncard_fus0 : ∀ c : C,
      (algFusionRel Φ₀' c).ncard = (algFusionRel Φ₀' (φ₁.1 c)).ncard := by
    intro c
    classical
    let _ : Fintype C := hC.isRelRainbow.finite.fintype
    let orb : C → Set C := fun c₀ ↦ {d : C | ∃ ψ ∈ Φ₀', ψ.1 c₀ = d}
    have horb_card : ∀ c₀ : C, (algFusionRel Φ₀' c₀).ncard = (orb c₀).ncard * Nat.card H := by
      intro c₀
      let F₀ : Finset C := (Set.toFinite (orb c₀)).toFinset
      have hbi : algFusionRel Φ₀' c₀ = ↑(F₀.biUnion fun d ↦ (Set.toFinite d.1).toFinset) := by
        ext p
        rw [mem_algFusionRel_iff, Finset.mem_coe, Finset.mem_biUnion]
        dsimp only [F₀]
        constructor
        · rintro ⟨ψ, hψ, hp⟩
          refine ⟨ψ.1 c₀, ?_, ?_⟩
          · rw [Set.Finite.mem_toFinset]; exact ⟨ψ, hψ, rfl⟩
          · rw [Set.Finite.mem_toFinset]; exact hp
        · rintro ⟨d, hd, hp⟩
          rw [Set.Finite.mem_toFinset] at hd hp
          obtain ⟨ψ, hψ, rfl⟩ := hd
          exact ⟨ψ, hψ, hp⟩
      rw [hbi, Set.ncard_coe_finset, Finset.card_biUnion]
      · have hsum : ∑ d ∈ F₀, (Set.toFinite d.1).toFinset.card = ∑ _d ∈ F₀, Nat.card H := by
          refine Finset.sum_congr rfl fun d _ ↦ ?_
          rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
          exact hC_card d.1 d.2
        rw [hsum, Finset.sum_const, smul_eq_mul, ← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
      · intro d₁ _ d₂ _ hne
        change Disjoint (Set.toFinite d₁.1).toFinset (Set.toFinite d₂.1).toFinset
        rw [Finset.disjoint_iff_ne]
        intro p₁ hp₁ p₂ hp₂ heqp
        rw [Set.Finite.mem_toFinset] at hp₁ hp₂
        subst heqp
        exact hne (Subtype.ext (hC.isRelRainbow.eq_of_mem d₁.2 d₂.2 hp₁ hp₂))
    have heqv_orb : orb c ≃ orb (φ₁.1 c) :=
      { toFun := fun x ↦ ⟨φ₁.1 x.1, by
          obtain ⟨ψ, hψ, hd⟩ := x.2
          refine ⟨φ₁ * ψ * φ₁⁻¹, hconj_Φ₀' ψ hψ, ?_⟩
          rw [← hd]
          simp [mul_assoc]⟩
        invFun := fun x ↦ ⟨φ₁⁻¹.1 x.1, by
          obtain ⟨ψ, hψ, hd⟩ := x.2
          refine ⟨φ₁⁻¹ * ψ * φ₁, hconj_inv_Φ₀' ψ hψ, ?_⟩
          rw [← hd]
          simp [Equiv.Perm.mul_apply]⟩
        left_inv := fun x ↦ Subtype.ext (by
          change (φ₁⁻¹ * φ₁).1 x.1 = x.1
          simp)
        right_inv := fun x ↦ Subtype.ext (by
          change (φ₁ * φ₁⁻¹).1 x.1 = x.1
          simp) }
    rw [horb_card c, horb_card (φ₁.1 c), Set.ncard_congr' heqv_orb]
  have hex_split : ∃ c₀ : C, algFusionRel Φ₀' c₀ ≠ algFusionRel Φ₀' (φ₁.1 c₀) := by
    by_contra! hall
    apply hne_hat_C₀
    rw [hEq]
    ext s
    constructor
    · rintro ⟨c, rfl⟩
      refine ⟨c, ?_⟩
      rw [hfus_union c, ← hall c, Set.union_self]
    · rintro ⟨c, rfl⟩
      refine ⟨c, ?_⟩
      rw [hfus_union c, ← hall c, Set.union_self]
  obtain ⟨c₀, hc₀_ne⟩ := hex_split
  let b₁ := algFusionRel Φ₀' c₀
  let b₂ := algFusionRel Φ₀' (φ₁.1 c₀)
  have hb₁_mem : b₁ ∈ C₀ := ⟨c₀, rfl⟩
  have hb₂_mem : b₂ ∈ C₀ := ⟨φ₁.1 c₀, rfl⟩
  have hb₁₂_disj : Disjoint b₁ b₂ := Set.disjoint_left.mpr fun p hp₁ hp₂ ↦
    hc₀_ne (hC₀.isRelRainbow.eq_of_mem hb₁_mem hb₂_mem hp₁ hp₂)
  have hs₀_eq : algFusionRel Φ c₀ = b₁ ∪ b₂ := hfus_union c₀
  have hs₀_mem : algFusionRel Φ c₀ ∈ hatRelSet S := hEq ▸ ⟨c₀, rfl⟩
  obtain ⟨a₀, ha₀⟩ := mem_hatRelSet_iff.mp hs₀_mem
  have hb₁_half : 2 * b₁.ncard = Nat.card S := by
    have hcard_un : (b₁ ∪ b₂).ncard = b₁.ncard + b₂.ncard :=
      Set.ncard_union_eq hb₁₂_disj (Set.toFinite b₁) (Set.toFinite b₂)
    have hb_eq : b₁.ncard = b₂.ncard := hncard_fus0 c₀
    have hs_card : (algFusionRel Φ c₀).ncard = Nat.card S := by
      rw [← ha₀]; exact ncard_hatRel a₀
    rw [hs₀_eq, hcard_un, ← hb_eq] at hs_card
    omega
  have hnot_hom_C₀ : ¬ IsHomogeneousRelRainbow C₀ := by
    intro hhom
    have hreg := isRegularRelRainbow_of_isRelCoherentConfig_of_isHomogeneous hC₀ hhom
    have hle := ncard_regularRel (hC₀.isRelRainbow.nonempty hb₁_mem) (hreg b₁ hb₁_mem)
    have hpos : 0 < Nat.card S := Nat.card_pos
    omega
  let d : C := ⟨relAt C 1 1, hC.isRelRainbow.relAt_mem 1 1⟩
  have hd11 : ((1 : S), (1 : S)) ∈ d.1 := hC.isRelRainbow.mem_relAt 1 1
  have hdiag_fus : algFusionRel Φ d = fullDiagRel S := by
    have hm : algFusionRel Φ d ∈ hatRelSet S := hEq ▸ ⟨d, rfl⟩
    obtain ⟨e, he⟩ := mem_hatRelSet_iff.mp hm
    have h11 : ((1 : S), (1 : S)) ∈ hatRel e := by
      rw [he]
      exact (mem_algFusionRel_iff Φ).mpr ⟨1, Φ.one_mem, hd11⟩
    have he1 : e = 1 := by simpa [mem_hatRel_iff, mul_one] using h11
    rw [← he, he1]
    ext ⟨x, y⟩
    simp [mem_hatRel_iff, mem_fullDiagRel_iff]
  let d₁ := algFusionRel Φ₀' d
  let d₂ := algFusionRel Φ₀' (φ₁.1 d)
  have hd₁_mem : d₁ ∈ C₀ := ⟨d, rfl⟩
  have hd₂_mem : d₂ ∈ C₀ := ⟨φ₁.1 d, rfl⟩
  have hd_ne : d₁ ≠ d₂ := by
    intro heq
    apply hnot_hom_C₀
    rw [isHomogeneousRelRainbow_iff]
    have hfd : fullDiagRel S = d₁ := by
      rw [← hdiag_fus, hfus_union d]
      change d₁ ∪ d₂ = d₁
      rw [← heq, Set.union_self]
    exact hfd ▸ hd₁_mem
  have hd₁₂_disj : Disjoint d₁ d₂ := Set.disjoint_left.mpr fun p hp₁ hp₂ ↦
    hd_ne (hC₀.isRelRainbow.eq_of_mem hd₁_mem hd₂_mem hp₁ hp₂)
  have hd₁_half : 2 * d₁.ncard = Nat.card S := by
    have hcard_un : (d₁ ∪ d₂).ncard = d₁.ncard + d₂.ncard :=
      Set.ncard_union_eq hd₁₂_disj (Set.toFinite d₁) (Set.toFinite d₂)
    have hd_eq : d₁.ncard = d₂.ncard := hncard_fus0 d
    have hfd_card : (fullDiagRel S).ncard = Nat.card S := by
      have hfd1 : fullDiagRel S = hatRel (1 : S) := by
        ext ⟨x, y⟩; simp [mem_hatRel_iff, mem_fullDiagRel_iff]
      rw [hfd1]
      exact ncard_hatRel (1 : S)
    have hun : d₁ ∪ d₂ = fullDiagRel S := by rw [← hfus_union d, hdiag_fus]
    rw [hun, hfd_card, ← hd_eq] at hcard_un
    omega
  let T := relCoherentClosure (hatRelSet S)
  have hT_cfg : IsRelCoherentConfig T := isRelCoherentConfig_relCoherentClosure (hatRelSet S)
  have hfus_T_C₀ : IsFusion T C₀ := by
    cases nonempty_fintype S
    classical
    rw [← rainbowAlgebra_le_iff_isFusion ℂ hT_cfg.isRelRainbow hC₀.isRelRainbow]
    have hle_alg : coherentClosure (relAdjMatrix ℂ '' hatRelSet S) ≤ hC₀.coherentAlgebra := by
      rw [coherentClosure_le_iff]
      rintro _ ⟨s, hs, rfl⟩
      change relAdjMatrix ℂ s ∈ hC₀.coherentAlgebra
      rw [IsRelCoherentConfig.mem_coherentAlgebra_iff]
      have hsub_alg := (rainbowAlgebra_le_iff_isFusion ℂ hRain hC₀.isRelRainbow).mpr hfus_hat_C₀
      exact hsub_alg (relAdjMatrix_mem_rainbowAlgebra ℂ hRain hs)
    intro M hM
    rw [RainbowAlgebra.mem_toSubmodule, mem_rainbowAlgebra_iff] at hM
    dsimp only [T] at hM
    rw [relCoherentClosure_eq_relSet, RainbowAlgebra.span_relAdjMatrix_relSet,
      CoherentJordanAlgebra.mem_toSubmodule] at hM
    rw [RainbowAlgebra.mem_toSubmodule, ← IsRelCoherentConfig.mem_coherentAlgebra_iff hC₀]
    exact hle_alg ((CoherentAlgebra.mem_toCoherentJordanAlgebra_iff _).mp hM)
  obtain ⟨t, ht_mem, hd₁_sub⟩ :=
    (isFusion_iff_forall_subset hT_cfg.isRelRainbow hC₀.isRelRainbow).mp hfus_T_C₀ d₁ hd₁_mem
  have hd₁_le_t : d₁.ncard ≤ t.ncard := Set.ncard_le_ncard hd₁_sub (Set.toFinite t)
  have ht_orb : t ∈ orbitalRelSet (rightNucleusPermSubgroup S) S := by
    rwa [← relCoherentClosure_hatRelSet_eq]
  have ht_card : t.ncard = Nat.card (Loop.rightNucleus S) := by
    rw [ncard_eq_card_of_mem_orbitalRelSet (rightNucleusPermSubgroup S) (prop_L911 S).2.1 ht_orb]
    exact (prop_L911 S).2.2
  have hrn_eq : Loop.rightNucleus S = Loop.center S := by
    rw [hRA.isMoufang.rightNucleus_eq_nucleus, hRA.nucleus_eq_center hna]
  have hS_eight : Nat.card S = 8 * Nat.card (Loop.center S) :=
    hRA.card_eq_eight_mul_card_center hna
  have hcen_pos : 0 < Nat.card (Loop.center S) := by
    have : Nonempty (Loop.center S) := ⟨⟨1, Loop.one_mem_center⟩⟩
    exact Nat.card_pos
  have hrn_card : Nat.card (Loop.rightNucleus S) = Nat.card (Loop.center S) := by
    rw [hrn_eq]
  omega

end AutonomyTheorem

end Papers.arxiv_2509_04068
