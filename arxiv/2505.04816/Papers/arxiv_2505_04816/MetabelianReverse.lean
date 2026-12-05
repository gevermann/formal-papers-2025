module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dan Segal, "On some relatively free pro-p
   groups", arXiv:2505.04816, https://arxiv.org/abs/2505.04816. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_04816.MetabelianFA
public import Papers.arxiv_2505_04816.CyclicModule

import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
import TauCeti.Topology.Algebra.Group.Profinite.Free.ULift
import TauCeti.Topology.Algebra.Group.Profinite.ProP.Burnside

/-!
# Reverse Direction of Theorem `\ref{meta}` (`[M]`, Th. 1)

Proves `nonempty_continuousMulEquiv_freeMetabelianProP_of_realize`: any profinite group
realizing `metabelianFASentence p` is topologically isomorphic to `FreeMetabelianProP p` ($F/D_2$)
under standard Lean axioms.

## Main declarations
* `Papers.arxiv_2505_04816.nonempty_continuousMulEquiv_freeMetabelianProP_of_realize`

## Source correspondence
* `main.tex` (`arXiv:2505.04816`, `\ref{meta}`, lines 174–176).

## Formalization Notes
None.
-/

public section

open TauCeti Multiplicative Additive
open scoped commutatorElement

namespace Papers.arxiv_2505_04816

section ReverseMeta

private lemma commElem_mem_normal {G : Type*} [Group G] {A : Subgroup G} [A.Normal]
    {a : G} (ha : a ∈ A) (g : G) : commElem a g ∈ A := by
  have h2 : g⁻¹ * a * g ∈ A := by simpa [mul_assoc] using ‹A.Normal›.conj_mem a ha g⁻¹
  simpa [commElem_def, mul_assoc] using A.mul_mem (A.inv_mem ha) h2

private def commSubgroupA {G : Type*} [Group G] (A : Subgroup G) [A.Normal]
    (hAcomm : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a) (x y : G) : Subgroup A where
  carrier := {a : A | (a : G) ∈ twoGenCommSet (A : Set G) x y}
  one_mem' := ⟨1, A.one_mem, 1, A.one_mem, by simp⟩
  mul_mem' := by
    rintro a b ⟨a₁, ha₁, a₂, ha₂, ha⟩ ⟨b₁, hb₁, b₂, hb₂, hb⟩
    have hc : ∀ u ∈ A, ∀ v ∈ A, Commute u v := fun u hu v hv ↦ hAcomm u hu v hv
    refine ⟨a₁ * b₁, A.mul_mem ha₁ hb₁, a₂ * b₂, A.mul_mem ha₂ hb₂, ?_⟩
    change (a : G) * (b : G) = commElem (a₁ * b₁) x * commElem (a₂ * b₂) y
    rw [ha, hb, commElem_mul_left_of_abelian_normal hc (m₁ := ⟨a₁, ha₁⟩) (m₂ := ⟨b₁, hb₁⟩) x,
      commElem_mul_left_of_abelian_normal hc (m₁ := ⟨a₂, ha₂⟩) (m₂ := ⟨b₂, hb₂⟩) y,
      mul_assoc, mul_assoc, ← mul_assoc (commElem a₂ y),
      hAcomm _ (commElem_mem_normal ha₂ y) _ (commElem_mem_normal hb₁ x)]
    simp [mul_assoc]
  inv_mem' := by
    rintro a ⟨a₁, ha₁, a₂, ha₂, ha⟩
    have hc : ∀ u ∈ A, ∀ v ∈ A, Commute u v := fun u hu v hv ↦ hAcomm u hu v hv
    have hc_inv (z : G) (hz : z ∈ A) (w : G) : commElem z⁻¹ w = (commElem z w)⁻¹ :=
      eq_inv_of_mul_eq_one_left <| by
        rw [← commElem_mul_left_of_abelian_normal hc (m₁ := ⟨z⁻¹, A.inv_mem hz⟩)
          (m₂ := ⟨z, hz⟩) w, inv_mul_cancel, commElem_one_left]
    refine ⟨a₁⁻¹, A.inv_mem ha₁, a₂⁻¹, A.inv_mem ha₂, ?_⟩
    change (a : G)⁻¹ = commElem a₁⁻¹ x * commElem a₂⁻¹ y
    rw [ha, hc_inv a₁ ha₁ x, hc_inv a₂ ha₂ y, mul_inv_rev,
      hAcomm _ (A.inv_mem (commElem_mem_normal ha₂ y)) _ (A.inv_mem (commElem_mem_normal ha₁ x))]

private lemma isProP_of_metabelianFA
    {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G]
    {x y : G} {A : Subgroup G} [A.Normal] (hA_closed : IsClosed (A : Set G))
    (hAcar : (A : Set G) = twoGenCommSet Set.univ x y)
    (hAcomm : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a) (huA : commElem y x ∈ A)
    (hcomm_all : ∀ g₁ g₂ : G, commElem g₁ g₂ ∈ A)
    (hmod0 : ∀ a ∈ twoGenCommSet Set.univ x y, ∀ g : G,
      ∃ b₁ ∈ twoGenCommSet Set.univ x y, ∃ b₂ ∈ twoGenCommSet Set.univ x y,
        commElem a g = commElem b₁ x * commElem b₂ y)
    (hmod1 : ∀ a ∈ twoGenCommSet Set.univ x y, ∀ b₁ ∈ twoGenCommSet Set.univ x y,
      ∀ b₂ ∈ twoGenCommSet Set.univ x y,
        commElem y x ≠ a ^ p * commElem b₁ x * commElem b₂ y)
    (hmod2 : ∀ m ∈ twoGenCommSet Set.univ x y,
      (∀ g : G, g ∉ twoGenCommSet Set.univ x y →
        ∃ b ∈ twoGenCommSet Set.univ x y, m = commElem b g) → m = 1)
    (hmod3 : ∀ m ∈ twoGenCommSet Set.univ x y, m ≠ 1 →
      ∀ g : G, g⁻¹ * m * g = m → g ∈ twoGenCommSet Set.univ x y)
    (hmod4 : ∀ g : G, g ∉ twoGenCommSet Set.univ x y →
      ∀ z ∈ twoGenCommSet Set.univ x y, commElem y x ≠ commElem z g) :
    IsProP p A ∧ IsProP p G := by
  let _ : CompactSpace A := isCompact_iff_compactSpace.mp hA_closed.isCompact
  let _ : CommGroup A :=
    { (inferInstance : Group A) with mul_comm := fun a b ↦ Subtype.ext (hAcomm a.1 a.2 b.1 b.2) }
  let _ : MulDistribMulAction G A :=
    { smul := fun g a ↦ ⟨g * (a : G) * g⁻¹, ‹A.Normal›.conj_mem a.1 a.2 g⟩
      one_smul := fun a ↦ Subtype.ext (by change (1 : G) * (a : G) * (1 : G)⁻¹ = _; simp)
      mul_smul := fun g h a ↦ Subtype.ext (by
        change (g * h) * (a : G) * (g * h)⁻¹ = g * (h * (a : G) * h⁻¹) * g⁻¹; group)
      smul_mul := fun g a b ↦ Subtype.ext (by
        change g * ((a : G) * (b : G)) * g⁻¹ = (g * (a : G) * g⁻¹) * (g * (b : G) * g⁻¹); group)
      smul_one := fun g ↦ Subtype.ext (by change g * (1 : G) * g⁻¹ = 1; simp) }
  let _ : ContinuousSMul G A := ⟨continuous_induced_rng.mpr
    ((continuous_fst.mul (continuous_subtype_val.comp continuous_snd)).mul continuous_fst.inv)⟩
  have hactionComm (a : A) (g : G) : ((actionComm a g : A) : G) = commElem (a : G) g⁻¹ := by
    change (a : G)⁻¹ * (g * (a : G) * g⁻¹) = (a : G)⁻¹ * (g⁻¹)⁻¹ * (a : G) * g⁻¹; simp [mul_assoc]
  have hC_eq : actionCentralizer G A = A := by
    ext g; change (∀ a : A, g • a = a) ↔ g ∈ A
    refine ⟨fun hg ↦ ?_, fun hg a ↦ Subtype.ext ?_⟩
    · have hu1 : commElem y x ≠ 1 := fun h1 ↦ by
        have h := hmod1 1 (hAcar ▸ A.one_mem) 1 (hAcar ▸ A.one_mem) 1 (hAcar ▸ A.one_mem)
        simp only [one_pow, commElem_one_left, mul_one] at h; exact h h1
      have hgu : g * commElem y x * g⁻¹ = commElem y x :=
        congrArg Subtype.val (hg ⟨commElem y x, huA⟩)
      have hgu' : g⁻¹ * commElem y x * g = commElem y x := by nth_rw 1 [← hgu]; group
      rw [← SetLike.mem_coe, hAcar]; exact hmod3 (commElem y x) (hAcar ▸ huA) hu1 g hgu'
    · change g * (a : G) * g⁻¹ = (a : G); rw [hAcomm g hg (a : G) a.2]; group
  let commSub := commSubgroupA A hAcomm x y
  have hA_proP : IsProP p A := by
    refine isProP_of_prof_criterion (G := G) (M := A) ?_ ?_ ?_
    · refine ⟨⟨commElem y x, huA⟩, fun a k gs bs hcontra ↦ ?_⟩
      obtain ⟨b₁, hb₁, b₂, hb₂, hprod_eq⟩ : (∏ i : Fin k, actionComm (bs i) (gs i) : A) ∈ commSub :=
        commSub.prod_mem fun i _ ↦ by
          change ((actionComm (bs i) (gs i) : A) : G) ∈ twoGenCommSet (A : Set G) x y
          rw [hactionComm]
          obtain ⟨b₁, hb₁, b₂, hb₂, heq⟩ := hmod0 (bs i : G) (hAcar ▸ (bs i).2) (gs i)⁻¹
          rw [← hAcar] at hb₁ hb₂; exact ⟨b₁, hb₁, b₂, hb₂, heq⟩
      have hval : commElem y x = (a : G) ^ p * (commElem b₁ x * commElem b₂ y) := by
        simpa [hprod_eq] using congrArg Subtype.val hcontra
      rw [← mul_assoc] at hval
      exact hmod1 (a : G) (hAcar ▸ a.2) b₁ (hAcar ▸ hb₁) b₂ (hAcar ▸ hb₂) hval
    · intro m hm; apply Subtype.ext
      refine hmod2 (m : G) (hAcar ▸ m.2) fun g hg ↦ ?_
      have hginv : g⁻¹ ∉ actionCentralizer G A := by
        rw [hC_eq, Subgroup.inv_mem_iff, ← SetLike.mem_coe, hAcar]; exact hg
      obtain ⟨a, ha⟩ := hm g⁻¹ hginv
      have hval := congrArg Subtype.val ha
      exact ⟨a.1, hAcar ▸ a.2, by rwa [hactionComm, inv_inv] at hval⟩
    · intro m hm g hgm; rw [hC_eq]
      have hgm' : g * (m : G) * g⁻¹ = (m : G) := congrArg Subtype.val hgm
      have hgm'' : g⁻¹ * (m : G) * g = (m : G) := by nth_rw 1 [← hgm']; group
      rw [← SetLike.mem_coe, hAcar]
      exact hmod3 (m : G) (hAcar ▸ m.2) (fun h1 ↦ hm (Subtype.ext h1)) g hgm''
  let _ : CompactSpace (G ⧸ A) := Quotient.compactSpace
  let _ : TotallyDisconnectedSpace (G ⧸ A) := TauCeti.QuotientGroup.instTotallyDisconnectedSpace
  let _ : CommGroup (G ⧸ A) := { (inferInstance : Group (G ⧸ A)) with
    mul_comm := fun q₁ q₂ ↦ by
      obtain ⟨g₁, rfl⟩ := QuotientGroup.mk_surjective q₁
      obtain ⟨g₂, rfl⟩ := QuotientGroup.mk_surjective q₂
      rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq]
      simpa [commElem_def, mul_assoc] using hcomm_all g₂ g₁ }
  have hGA_proP : IsProP p (G ⧸ A) := by
    by_contra hnot
    have ⟨gBar, hgBar_mem, hgBar_ne⟩ : ∃ gBar ∈ proPKernel p (G ⧸ A), gBar ≠ 1 := by
      by_contra h; push Not at h
      exact hnot (proPKernel_eq_bot_iff.mp
        (eq_bot_iff.mpr fun z hz ↦ Subgroup.mem_bot.mpr (h z hz)))
    obtain ⟨g, hg_eq⟩ := QuotientGroup.mk'_surjective A gBar
    have hg_not_A : g ∉ A := fun hgA ↦ hgBar_ne <| by
      rw [← hg_eq, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]; exact hgA
    let C := actionCentralizer G A
    let _ : C.Normal := instNormal_actionCentralizer G A
    let _ : IsClosed (C : Set G) := isClosed_actionCentralizer G A
    let _ : CompactSpace (G ⧸ C) := Quotient.compactSpace
    let _ : TotallyDisconnectedSpace (G ⧸ C) := TauCeti.QuotientGroup.instTotallyDisconnectedSpace
    let eCA : (G ⧸ C) ≃ₜ* (G ⧸ A) := ContinuousMulEquiv.quotientCongr (.refl G) C A
      (by ext z; change z ∈ C.map (MonoidHom.id G) ↔ z ∈ A
          rw [Subgroup.map_id]; dsimp only [C]; rw [hC_eq])
    let _ : CommGroup (G ⧸ C) := { (inferInstance : Group (G ⧸ C)) with
      mul_comm := fun u v ↦ eCA.injective (by simp [mul_comm]) }
    let g' : G := g⁻¹
    have hg'C_mem : (g' : G ⧸ C) ∈ proPKernel p (G ⧸ C) := by
      have himg : eCA (g' : G ⧸ C) ∈ proPKernel p (G ⧸ A) := by
        rw [ContinuousMulEquiv.quotientCongr_mk]
        change ((g⁻¹ : G) : G ⧸ A) ∈ proPKernel p (G ⧸ A)
        rw [QuotientGroup.mk_inv, ← QuotientGroup.mk'_apply, hg_eq]
        exact (proPKernel p (G ⧸ A)).inv_mem hgBar_mem
      rw [← map_proPKernel_eq eCA (p := p)] at himg
      obtain ⟨w, hw, hweq⟩ := himg; rwa [← eCA.injective hweq]
    let K : Subgroup (G ⧸ C) := (Subgroup.zpowers (g' : G ⧸ C)).topologicalClosure
    have hK_le : K ≤ proPKernel p (G ⧸ C) := Subgroup.topologicalClosure_minimal _
      (Subgroup.zpowers_le.mpr hg'C_mem) isClosed_proPKernel
    let _ : CompactSpace K := isCompact_iff_compactSpace.mp
      (Subgroup.isClosed_topologicalClosure _).isCompact
    let _ : IsClosed ((⊤ : Subgroup A) : Set A) := isClosed_univ
    let _ : CompactSpace (⊤ : Subgroup A) := isCompact_iff_compactSpace.mp isClosed_univ.isCompact
    have hcop : ∀ (U : OpenNormalSubgroup (⊤ : Subgroup A)) (V : OpenNormalSubgroup K),
        Nat.Coprime (Nat.card (K ⧸ V.toSubgroup))
          (Nat.card ((⊤ : Subgroup A) ⧸ U.toSubgroup)) := fun U V ↦ by
      have _ : Finite ((⊤ : Subgroup A) ⧸ U.toSubgroup) :=
        Subgroup.quotient_finite_of_isOpen _ U.isOpen
      obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp (isProP_iff.mp hA_proP.top U)
      rw [hk]
      refine ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr fun hdvd ↦ ?_).symm.pow_right k
      obtain ⟨W, hW⟩ := Subgroup.exists_openNormalSubgroup_comap_le K V
      let Q := (G ⧸ C) ⧸ W.toSubgroup
      have _ : Finite Q := Subgroup.quotient_finite_of_isOpen _ W.isOpen
      let _ : Fintype Q := Fintype.ofFinite Q
      let _ : CommGroup Q := { (inferInstance : Group Q) with
        mul_comm := fun a b ↦ by
          obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective a
          obtain ⟨v, rfl⟩ := QuotientGroup.mk_surjective b
          rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, mul_comm] }
      have hdiscQ : DiscreteTopology Q := discreteTopology_of_isOpen_singleton_one <|
        (QuotientGroup.isQuotientMap_mk W.toSubgroup).isOpen_preimage.mp <| by
          simpa [Set.preimage, QuotientGroup.eq_one_iff] using W.isOpen
      let f : K →* Q := (QuotientGroup.mk' W.toSubgroup).comp K.subtype
      have hf_ker : f.ker ≤ V.toSubgroup := fun z hz ↦ hW <| by
        change (z : G ⧸ C) ∈ W.toSubgroup; rwa [← QuotientGroup.eq_one_iff]
      let q_f : K ⧸ f.ker →* K ⧸ V.toSubgroup :=
        QuotientGroup.map f.ker V.toSubgroup (MonoidHom.id K) (by simpa using hf_ker)
      have hq_f_surj : Function.Surjective q_f := fun z ↦ by
        obtain ⟨k, rfl⟩ := QuotientGroup.mk_surjective z; exact ⟨k, rfl⟩
      let _ : Finite f.range := Subtype.finite
      let _ : Fintype f.range := Fintype.ofFinite f.range
      have _ : Finite (K ⧸ f.ker) :=
        Finite.of_equiv f.range (QuotientGroup.quotientKerEquivRange f).toEquiv.symm
      have _ : Finite (K ⧸ V.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ V.isOpen
      have hp_dvd_range : p ∣ Fintype.card f.range := hdvd.trans <| by
        rw [← Nat.card_eq_fintype_card,
          ← Nat.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv]
        exact Subgroup.card_dvd_of_surjective hq_f_surj
      obtain ⟨y, hy_ord⟩ := exists_prime_orderOf_dvd_card p hp_dvd_range
      let S : Sylow p Q := default; let m := S.toSubgroup.index; let φ : Q →* Q := powMonoidHom m
      have hφ_p : IsPGroup p φ.range := fun ⟨_, z, rfl⟩ ↦ by
        obtain ⟨r, hr⟩ := IsPGroup.iff_card.mp S.isPGroup
        refine ⟨r, Subtype.ext ?_⟩; change (z ^ m) ^ p ^ r = 1
        rw [← hr, ← pow_mul, Subgroup.index_mul_card, Nat.card_eq_fintype_card, pow_card_eq_one]
      let _ : DiscreteTopology Q := hdiscQ
      let π : (G ⧸ C) →* φ.range := φ.rangeRestrict.comp (QuotientGroup.mk' W.toSubgroup)
      have hπ_cont : Continuous π :=
        (continuous_of_discreteTopology (f := φ.rangeRestrict)).comp QuotientGroup.continuous_mk
      obtain ⟨k₀, hk₀⟩ := y.2
      have hπk : π (k₀ : G ⧸ C) = 1 := (proPKernel_le_ker hφ_p.isProP π hπ_cont) (hK_le k₀.2)
      have hym : y ^ m = 1 := Subtype.ext <| by
        rw [Subgroup.coe_pow, ← hk₀]; exact congrArg Subtype.val hπk
      have hdvd_idx : orderOf y ∣ S.toSubgroup.index := orderOf_dvd_of_pow_eq_one hym
      rw [hy_ord] at hdvd_idx; exact S.not_dvd_index hdvd_idx
    obtain ⟨y₀, z₀, hy₀_fix, ha₀_decomp⟩ :=
      exists_fixed_mul_actionComm_of_coprime_quotients (N := (⊤ : Subgroup A))
        isClosed_univ (fun _ _ _ ↦ Subgroup.mem_top _) hcop
        ⟨⟨commElem y x, huA⟩, Subgroup.mem_top _⟩
    have hy₀_one : (y₀ : A) = 1 := by
      by_contra hy₀_ne
      have hfix : g' * ((y₀ : A) : G) * g'⁻¹ = ((y₀ : A) : G) := congrArg Subtype.val hy₀_fix
      have hfix' : g⁻¹ * ((y₀ : A) : G) * g = ((y₀ : A) : G) := by simpa [g', inv_inv] using hfix
      have hg_mem := hmod3 ((y₀ : A) : G) (hAcar ▸ (y₀ : A).2)
        (fun h1 ↦ hy₀_ne (Subtype.ext h1)) g hfix'
      exact hg_not_A (by rwa [← SetLike.mem_coe, hAcar])
    have ha_val := congrArg (fun u : A ↦ (u : G)) ha₀_decomp
    have hact_val : ((actionComm (z₀ : A) g' : A) : G) = commElem ((z₀ : A) : G) g := by
      change ((z₀ : A) : G)⁻¹ * (g' * ((z₀ : A) : G) * g'⁻¹) = commElem ((z₀ : A) : G) g
      simp [g', commElem_def, mul_assoc]
    change commElem y x = ((y₀ : A) : G) * ((actionComm (z₀ : A) g' : A) : G) at ha_val
    rw [congrArg Subtype.val hy₀_one, Subgroup.coe_one, one_mul, hact_val] at ha_val
    exact hmod4 g (by rw [← hAcar, SetLike.mem_coe]; exact hg_not_A)
      ((z₀ : A) : G) (hAcar ▸ (z₀ : A).2) ha_val
  refine ⟨hA_proP, isProP_of_exact_proP p hA_proP hGA_proP A.subtype continuous_subtype_val
    (QuotientGroup.mk' A) QuotientGroup.continuous_mk (QuotientGroup.mk'_surjective A) fun g ↦ ?_⟩
  rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
  exact ⟨fun hg ↦ ⟨⟨g, hg⟩, rfl⟩, fun ⟨⟨_, ha⟩, heq⟩ ↦ heq ▸ ha⟩

private lemma topologicalClosure_pair_eq_top_of_metabelianFA
    {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G] (hG_proP : IsProP p G) {x y : G}
    (hcov_all : ∀ g : G, ∃ a b : Fin p, (x ^ a.1 * y ^ b.1)⁻¹ * g ∈ frattiniTwoGenSet p x y) :
    (Subgroup.closure ({x, y} : Set G)).topologicalClosure = ⊤ := by
  refine hG_proP.eq_top_of_forall_not_le_openNormalSubgroup_index_eq
    (Subgroup.isClosed_topologicalClosure _) fun U hU_idx hHU ↦ ?_
  have hxU : x ∈ U.toSubgroup :=
    hHU (Subgroup.le_topologicalClosure _ (Subgroup.subset_closure (by simp)))
  have hyU : y ∈ U.toSubgroup :=
    hHU (Subgroup.le_topologicalClosure _ (Subgroup.subset_closure (by simp)))
  have hΦU : proPFrattini p G ≤ U.toSubgroup := proPFrattini_le hU_idx
  have hU_top : U.toSubgroup = ⊤ := eq_top_iff.mpr fun g _ ↦ by
    obtain ⟨a, b, z, n₁, n₂, hcov⟩ := hcov_all g
    have hc1 := hΦU (commutator_le_proPFrattini Fact.out
      (commElem_mem_commutator (Subgroup.mem_top n₁) (Subgroup.mem_top x)))
    have hc2 := hΦU (commutator_le_proPFrattini Fact.out
      (commElem_mem_commutator (Subgroup.mem_top n₂) (Subgroup.mem_top y)))
    have hmem : (x ^ a.1 * y ^ b.1)⁻¹ * g ∈ U.toSubgroup := by
      rw [hcov]
      exact U.toSubgroup.mul_mem (U.toSubgroup.mul_mem (hΦU (pow_mem_proPFrattini z)) hc1) hc2
    rw [show g = (x ^ a.1 * y ^ b.1) * ((x ^ a.1 * y ^ b.1)⁻¹ * g) by group]
    exact U.toSubgroup.mul_mem
      (U.toSubgroup.mul_mem (U.toSubgroup.pow_mem hxU a.1) (U.toSubgroup.pow_mem hyU b.1)) hmem
  exact (Fact.out : p.Prime).ne_one (hU_idx.symm.trans (Subgroup.index_eq_one.mpr hU_top))

private lemma exists_surjective_hom_of_metabelianFA
    {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G] (hG_proP : IsProP p G)
    {x y : G} (hgen : (Subgroup.closure ({x, y} : Set G)).topologicalClosure = ⊤)
    {A : Subgroup G} [A.Normal] (hA_closed : IsClosed (A : Set G))
    (hAcar : (A : Set G) = twoGenCommSet Set.univ x y)
    (hAcomm : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a)
    (hcomm_all : ∀ g₁ g₂ : G, commElem g₁ g₂ ∈ A) (htf : ∀ g : G, g ^ p ∈ A → g ∈ A)
    (hind_val : ∀ (a b : Fin p) (g : G), x ^ a.1 * y ^ b.1 * g ^ p ∈ A →
      a = ⟨0, (Fact.out : p.Prime).pos⟩ ∧ b = ⟨0, (Fact.out : p.Prime).pos⟩) :
    ∃ θ : freeProPTwo p →ₜ* G,
      θ (genX p) = x ∧ θ (genY p) = y ∧ Function.Surjective θ ∧
        (derivedSubgroup p).map θ.toMonoidHom = A ∧
        secondDerivedSubgroup p ≤ θ.toMonoidHom.ker ∧
        θ.toMonoidHom.ker ≤ derivedSubgroup p := by
  let f : ULift (Fin 2) → G := fun k ↦ if k.down = 0 then x else y
  let θ : freeProPTwo p →ₜ* G := (freeProP.lift hG_proP f).comp
    ((freeProP.uliftEquiv p (Fin 2)).symm : freeProPTwo p →ₜ* freeProP p (ULift (Fin 2)))
  have hθX : θ (genX p) = x := by simp [θ, f, genX_def]
  have hθY : θ (genY p) = y := by simp [θ, f, genY_def]
  have hθ_comm (a b : freeProPTwo p) : θ (commElem a b) = commElem (θ a) (θ b) := by
    simp only [commElem_def, map_mul, map_inv]
  have hθ_surj : Function.Surjective θ := by
    have hrange : Set.range f = {x, y} := by
      ext z; simp only [Set.mem_range, ULift.exists, Fin.exists_fin_two, Set.mem_insert_iff,
        Set.mem_singleton_iff, f]
      exact ⟨by rintro (rfl | rfl) <;> simp, by rintro (rfl | rfl) <;> simp⟩
    have hdense : Dense ((Subgroup.closure (Set.range f) : Subgroup G) : Set G) := by
      rw [hrange, dense_iff_closure_eq, ← Subgroup.topologicalClosure_coe, hgen, Subgroup.coe_top]
    exact (freeProP.lift_surjective hG_proP hdense).comp
      (freeProP.uliftEquiv p (Fin 2)).symm.surjective
  have hD_le_comap : derivedSubgroup p ≤ A.comap θ.toMonoidHom := by
    refine Subgroup.topologicalClosure_minimal _ ?_ (hA_closed.preimage θ.continuous)
    rw [Subgroup.commutator_le]; intro a _ b _; rw [Subgroup.mem_comap]; change θ ⁅a, b⁆ ∈ A
    rw [show ⁅a, b⁆ = commElem a⁻¹ b⁻¹ by simp [commElem_def, commutatorElement_def], hθ_comm]
    exact hcomm_all _ _
  have hD_map : (derivedSubgroup p).map θ.toMonoidHom = A := by
    refine le_antisymm (Subgroup.map_le_iff_le_comap.mpr hD_le_comap) fun a ha ↦ ?_
    obtain ⟨g₁, _, g₂, _, rfl⟩ := show a ∈ twoGenCommSet Set.univ x y by rwa [← hAcar]
    obtain ⟨f₁, rfl⟩ := hθ_surj g₁; obtain ⟨f₂, rfl⟩ := hθ_surj g₂
    refine ⟨commElem f₁ (genX p) * commElem f₂ (genY p), ?_, ?_⟩
    · rw [derivedSubgroup_eq_commutator_top]
      exact Subgroup.mul_mem _
        (commElem_mem_commutator (Subgroup.mem_top f₁) (Subgroup.mem_top (genX p)))
        (commElem_mem_commutator (Subgroup.mem_top f₂) (Subgroup.mem_top (genY p)))
    · change θ (commElem f₁ (genX p) * commElem f₂ (genY p)) = commElem (θ f₁) x * commElem (θ f₂) y
      rw [map_mul, hθ_comm, hθ_comm, hθX, hθY]
  have hsec_le : secondDerivedSubgroup p ≤ θ.toMonoidHom.ker := by
    refine Subgroup.topologicalClosure_minimal _ ?_ θ.isClosed_ker
    rw [Subgroup.commutator_le]; intro d₁ hd₁ d₂ hd₂; rw [MonoidHom.mem_ker]; change θ ⁅d₁, d₂⁆ = 1
    rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    exact hAcomm _ (hD_le_comap hd₁) _ (hD_le_comap hd₂)
  let _ : CompactSpace (G ⧸ A) := Quotient.compactSpace
  let _ : TotallyDisconnectedSpace (G ⧸ A) := TauCeti.QuotientGroup.instTotallyDisconnectedSpace
  let _ : CommGroup (G ⧸ A) := { (inferInstance : Group (G ⧸ A)) with
    mul_comm := fun q₁ q₂ ↦ by
      obtain ⟨g₁, rfl⟩ := QuotientGroup.mk_surjective q₁
      obtain ⟨g₂, rfl⟩ := QuotientGroup.mk_surjective q₂
      rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq]
      simpa [commElem_def, mul_assoc] using hcomm_all g₂ g₁ }
  let ψ : freeProPTwo p →ₜ* G ⧸ A :=
    { toMonoidHom := (QuotientGroup.mk' A).comp θ.toMonoidHom
      continuous_toFun := QuotientGroup.continuous_mk.comp θ.continuous }
  have hD_le_ψ : derivedSubgroup p ≤ ψ.toMonoidHom.ker := fun d hd ↦
    (QuotientGroup.eq_one_iff _).mpr (hD_le_comap hd)
  let ψBar : AbelianQuot p →ₜ* G ⧸ A := ψ.quotientLift (derivedSubgroup p) hD_le_ψ
  have _ : IsClosed (derivedSubgroup p : Set (freeProPTwo p)) := isClosed_derivedSubgroup p
  let _ : CompactSpace (AbelianQuot p) := Quotient.compactSpace
  let _ : TotallyDisconnectedSpace (AbelianQuot p) :=
    TauCeti.QuotientGroup.instTotallyDisconnectedSpace
  let eX : AbelianQuot p ≃ₜ* Multiplicative (Fin 2 → ℤ_[p]) := abelianQuotTopEquiv p
  let ψCoord : Multiplicative (Fin 2 → ℤ_[p]) →ₜ* G ⧸ A :=
    ψBar.comp (eX.symm : Multiplicative (Fin 2 → ℤ_[p]) →ₜ* AbelianQuot p)
  have hψ_pt (i : Fin 2) (gi : freeProPTwo p) (hgi : gi = freeProP.of i) :
      ψCoord (Multiplicative.ofAdd (Pi.single i 1)) = (θ gi : G ⧸ A) := by
    have hei : eX (gi : AbelianQuot p) = Multiplicative.ofAdd (Pi.single i 1) := by
      rw [hgi]
      change freeProP.abelianizationEquiv p (Fin 2)
          ((freeProP.of i : freeProPTwo p) : TopologicalAbelianization (freeProP p (Fin 2))) = _
      rw [freeProP.abelianizationEquiv_mk, freeProP.exponentSum_of]
    change ψBar (eX.symm (Multiplicative.ofAdd (Pi.single i 1))) = (θ gi : G ⧸ A)
    rw [← hei, ContinuousMulEquiv.symm_apply_apply, ContinuousMonoidHom.quotientLift_mk]; rfl
  have hψ0 : ψCoord (Multiplicative.ofAdd (Pi.single 0 1)) = (x : G ⧸ A) := by
    rw [hψ_pt 0 (genX p) (genX_def p), hθX]
  have hψ1 : ψCoord (Multiplicative.ofAdd (Pi.single 1 1)) = (y : G ⧸ A) := by
    rw [hψ_pt 1 (genY p) (genY_def p), hθY]
  have hker_coord : ∀ (n : ℕ) (v : Fin 2 → ℤ_[p]),
      ψCoord (Multiplicative.ofAdd v) = 1 → ∀ i : Fin 2, (p : ℤ_[p]) ^ n ∣ v i := fun n ↦ by
    induction n with
    | zero => intro _ _ _; rw [pow_zero]; exact one_dvd _
    | succ n ih =>
      intro v hv i
      let c : Fin 2 → Fin p := fun j ↦ ⟨(PadicInt.toZMod (v j)).val, ZMod.val_lt _⟩
      have hq (j : Fin 2) : ∃ qj : ℤ_[p], v j - ((c j).1 : ℤ_[p]) = (p : ℤ_[p]) * qj :=
        (PadicInt.toZMod_eq_zero_iff_dvd _).mp <| by
          rw [map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
      let q : Fin 2 → ℤ_[p] := fun j ↦ (hq j).choose
      have hq_spec (j : Fin 2) : v j - ((c j).1 : ℤ_[p]) = (p : ℤ_[p]) * q j := (hq j).choose_spec
      have hv_decomp : Multiplicative.ofAdd v = (Multiplicative.ofAdd (Pi.single 0 1)) ^ (c 0).1 *
          (Multiplicative.ofAdd (Pi.single 1 1)) ^ (c 1).1 * (Multiplicative.ofAdd q) ^ p := by
        apply Multiplicative.toAdd.injective; funext j; fin_cases j
        · simp only [toAdd_mul, toAdd_pow, toAdd_ofAdd, Pi.add_apply, nsmul_eq_mul]
          simpa using show v 0 = ((c 0).1 : ℤ_[p]) + (p : ℤ_[p]) * q 0 by rw [← hq_spec 0]; ring
        · simp only [toAdd_mul, toAdd_pow, toAdd_ofAdd, Pi.add_apply, nsmul_eq_mul]
          simpa using show v 1 = ((c 1).1 : ℤ_[p]) + (p : ℤ_[p]) * q 1 by rw [← hq_spec 1]; ring
      obtain ⟨g₀, hg₀⟩ := QuotientGroup.mk'_surjective A (ψCoord (Multiplicative.ofAdd q))
      have h1 : ((x ^ (c 0).1 * y ^ (c 1).1 * g₀ ^ p : G) : G ⧸ A) = 1 := by
        rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_pow, QuotientGroup.mk_pow,
          QuotientGroup.mk_pow, ← hψ0, ← hψ1, ← QuotientGroup.mk'_apply A g₀, hg₀,
          ← map_pow ψCoord, ← map_pow ψCoord, ← map_pow ψCoord, ← map_mul ψCoord,
          ← map_mul ψCoord, ← hv_decomp, hv]
      obtain ⟨hc0, hc1⟩ := hind_val (c 0) (c 1) g₀ ((QuotientGroup.eq_one_iff _).mp h1)
      have hv_eq_pq : v = fun j ↦ (p : ℤ_[p]) * q j := funext fun j ↦ by
        have hcj : (c j).1 = 0 := by fin_cases j <;> simp [hc0, hc1]
        rw [← sub_zero (v j), ← Nat.cast_zero, ← hcj, hq_spec j]
      have hgp : g₀ ^ p ∈ A := by
        rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, ← QuotientGroup.mk'_apply A g₀,
          hg₀, ← map_pow ψCoord, show (Multiplicative.ofAdd q) ^ p = Multiplicative.ofAdd v by
            rw [hv_decomp, congrArg Fin.val hc0, congrArg Fin.val hc1,
              pow_zero, pow_zero, one_mul, one_mul], hv]
      have hq_ker : ψCoord (Multiplicative.ofAdd q) = 1 := by
        rw [← hg₀, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]; exact htf g₀ hgp
      rw [hv_eq_pq, pow_succ']; exact mul_dvd_mul_left (p : ℤ_[p]) (ih q hq_ker i)
  have hker_le_D : θ.toMonoidHom.ker ≤ derivedSubgroup p := fun w hw ↦ by
    have hψBarw : ψBar (w : AbelianQuot p) = 1 := by
      have hw' : θ w = 1 := hw; simp [ψBar, ψ, hw']
    let v : Fin 2 → ℤ_[p] := (eX (w : AbelianQuot p)).toAdd
    have hv_eq : eX (w : AbelianQuot p) = Multiplicative.ofAdd v := rfl
    have hψv : ψCoord (Multiplicative.ofAdd v) = 1 := by
      change ψBar (eX.symm (Multiplicative.ofAdd v)) = 1; simpa [← hv_eq] using hψBarw
    have hv0 : v = 0 := funext fun i ↦ by
      by_contra hvi
      have hle := (PadicInt.mem_span_pow_iff_le_valuation (v i) hvi
        ((v i).valuation + 1)).mp (Ideal.mem_span_singleton.mpr
          (hker_coord ((v i).valuation + 1) v hψv i))
      omega
    exact (QuotientGroup.eq_one_iff w).mp <| eX.injective <| by rw [hv_eq, hv0, ofAdd_zero, map_one]
  exact ⟨θ, hθX, hθY, hθ_surj, hD_map, hsec_le, hker_le_D⟩

private lemma ker_le_secondDerived_of_metabelianFA
    {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G]
    {x y : G} {A : Subgroup G} [A.Normal] (hA_closed : IsClosed (A : Set G))
    (hAcar : (A : Set G) = twoGenCommSet Set.univ x y)
    (hAcomm : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a) (huA : commElem y x ∈ A) (hA_proP : IsProP p A)
    (hmod1 : ∀ a ∈ twoGenCommSet Set.univ x y, ∀ b₁ ∈ twoGenCommSet Set.univ x y,
      ∀ b₂ ∈ twoGenCommSet Set.univ x y,
        commElem y x ≠ a ^ p * commElem b₁ x * commElem b₂ y)
    (hmod6 : ∀ a ∈ twoGenCommSet Set.univ x y, ∀ b ∈ twoGenCommSet Set.univ x y,
      commElem a x = commElem b y →
      ∃ c ∈ twoGenCommSet Set.univ x y, a = commElem c y ∧ b = commElem c x)
    (hmod7 : ∀ a ∈ twoGenCommSet Set.univ x y,
      (∃ b₁ ∈ twoGenCommSet Set.univ x y, ∃ b₂ ∈ twoGenCommSet Set.univ x y,
        a ^ p = commElem b₁ x * commElem b₂ y) →
      ∃ c₁ ∈ twoGenCommSet Set.univ x y, ∃ c₂ ∈ twoGenCommSet Set.univ x y,
        a = commElem c₁ x * commElem c₂ y)
    (θ : freeProPTwo p →ₜ* G) (hθX : θ (genX p) = x) (hθY : θ (genY p) = y)
    (hD_map : (derivedSubgroup p).map θ.toMonoidHom = A)
    (hsec_le : secondDerivedSubgroup p ≤ θ.toMonoidHom.ker)
    (hker_le : θ.toMonoidHom.ker ≤ derivedSubgroup p) :
    θ.toMonoidHom.ker ≤ secondDerivedSubgroup p := by
  let _ : CompactSpace A := isCompact_iff_compactSpace.mp hA_closed.isCompact
  let _ : CommGroup A :=
    { (inferInstance : Group A) with mul_comm := fun a b ↦ Subtype.ext (hAcomm a.1 a.2 b.1 b.2) }
  let _ : Module (IwasawaAlgebraTwo p) (Additive (QuotientD1D2 p)) := moduleQuotientD1D2 p
  have hθ_comm (a b : freeProPTwo p) : θ (commElem a b) = commElem (θ a) (θ b) := by
    simp only [commElem_def, map_mul, map_inv]
  have hD_le : derivedSubgroup p ≤ A.comap θ.toMonoidHom :=
    Subgroup.map_le_iff_le_comap.mp hD_map.le
  let θ_D : derivedSubgroup p →ₜ* A :=
    { toFun := fun d ↦ ⟨θ (d : freeProPTwo p), hD_le d.2⟩
      map_one' := Subtype.ext (map_one θ)
      map_mul' := fun d₁ d₂ ↦ Subtype.ext (map_mul θ (d₁ : freeProPTwo p) (d₂ : freeProPTwo p))
      continuous_toFun := continuous_induced_rng.mpr (θ.continuous.comp continuous_subtype_val) }
  have hsub_le_ker :
      (secondDerivedSubgroup p).subgroupOf (derivedSubgroup p) ≤ θ_D.toMonoidHom.ker :=
    fun _ hd ↦ Subtype.ext (hsec_le (Subgroup.mem_subgroupOf.mp hd))
  let θ_M1_mul : QuotientD1D2 p →ₜ* A :=
    θ_D.quotientLift ((secondDerivedSubgroup p).subgroupOf (derivedSubgroup p)) hsub_le_ker
  have hθ_M1_mk (d : derivedSubgroup p) : θ_M1_mul (QuotientGroup.mk d) = θ_D d :=
    ContinuousMonoidHom.quotientLift_mk θ_D _ hsub_le_ker d
  have hθ_M1_surj : Function.Surjective θ_M1_mul := fun a ↦ by
    obtain ⟨d, hd, hda⟩ :=
      show (a : G) ∈ (derivedSubgroup p).map θ.toMonoidHom from hD_map.symm ▸ a.2
    exact ⟨QuotientGroup.mk ⟨d, hd⟩, by rw [hθ_M1_mk]; exact Subtype.ext hda⟩
  let eM1 : MvPowerSeries (Fin 2) ℤ_[p] → Additive (QuotientD1D2 p) :=
    fun f ↦ freeCyclicActionEquiv p ((iwasawaTwoMvPowerSeriesEquiv p).symm f)
  have heM1_surj : Function.Surjective eM1 :=
    (freeCyclicActionEquiv p).surjective.comp (iwasawaTwoMvPowerSeriesEquiv p).symm.surjective
  let ψ_mul : MvPowerSeries (Fin 2) ℤ_[p] → A := fun f ↦ θ_M1_mul (Additive.toMul (eM1 f))
  have hψ_surj : Function.Surjective ψ_mul :=
    hθ_M1_surj.comp (Additive.toMul.surjective.comp heM1_surj)
  have hψ_add (f g : MvPowerSeries (Fin 2) ℤ_[p]) : ψ_mul (f + g) = ψ_mul f * ψ_mul g := by
    dsimp only [ψ_mul, eM1]; rw [map_add, map_add, toMul_add, map_mul]
  have hψ_neg (f : MvPowerSeries (Fin 2) ℤ_[p]) : ψ_mul (-f) = (ψ_mul f)⁻¹ := by
    dsimp only [ψ_mul, eM1]; rw [map_neg, map_neg, toMul_neg, map_inv]
  have hψ_sub (f g : MvPowerSeries (Fin 2) ℤ_[p]) : ψ_mul (f - g) = ψ_mul f * (ψ_mul g)⁻¹ := by
    rw [sub_eq_add_neg, hψ_add, hψ_neg]
  have hψ_one : ψ_mul 1 = ⟨commElem y x, huA⟩ := by
    dsimp only [ψ_mul, eM1]
    rw [map_one, freeCyclicActionEquiv_apply, one_smul, uBar_def, toMul_ofMul, hθ_M1_mk]
    exact Subtype.ext <| by change θ (commU p) = commElem y x; rw [commU_def, hθ_comm, hθX, hθY]
  have hψ_smul (c : ℤ_[p]) (f : MvPowerSeries (Fin 2) ℤ_[p]) :
      ψ_mul (c • f) = hA_proP.padicPow (ψ_mul f) c := by
    let _ : Module ℤ_[p] (Additive (QuotientD1D2 p)) := (isProP_quotientD1D2 p).module
    have _ : IsScalarTower ℤ_[p] (IwasawaAlgebraTwo p) (Additive (QuotientD1D2 p)) :=
      (isProP_quotientD1D2 p).isScalarTower_completedGroupAlgebraModule (AbelianQuot p)
    have hr : (iwasawaTwoMvPowerSeriesEquiv p).symm (c • f) =
        algebraMap ℤ_[p] (IwasawaAlgebraTwo p) c • (iwasawaTwoMvPowerSeriesEquiv p).symm f := by
      rw [map_smul, algebraMap_smul]
    have hmod_smul : eM1 (c • f) = c • eM1 f := by
      dsimp only [eM1]; rw [hr, map_smul, algebraMap_smul]
    have hpow : Additive.toMul (c • eM1 f) =
        (isProP_quotientD1D2 p).padicPow (Additive.toMul (eM1 f)) c := by
      rw [(isProP_quotientD1D2 p).module_smul c (eM1 f)]; rfl
    dsimp only [ψ_mul]; rw [hmod_smul, hpow]
    exact (isProP_quotientD1D2 p).map_padicPow hA_proP θ_M1_mul.toMonoidHom θ_M1_mul.continuous
      (Additive.toMul (eM1 f)) c
  have hψ_conj (g₀ : freeProPTwo p) (f : MvPowerSeries (Fin 2) ℤ_[p]) :
      (ψ_mul (((iwasawaTwoMvPowerSeriesEquiv p)
        (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) (g₀ : AbelianQuot p) - 1)) * f) : G) =
        commElem (ψ_mul f : G) (θ g₀) := by
    let m : Additive (QuotientD1D2 p) := eM1 f
    obtain ⟨d, hd⟩ := QuotientGroup.mk_surjective (Additive.toMul m)
    have hm_eq : m = Additive.ofMul (QuotientGroup.mk d) := by rw [hd]; rfl
    let r₀ : IwasawaAlgebraTwo p :=
      completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) (g₀ : AbelianQuot p) - 1
    have he_mul : eM1 (iwasawaTwoMvPowerSeriesEquiv p r₀ * f) = r₀ • m := by
      dsimp only [eM1, m]; rw [map_mul, AlgEquiv.symm_apply_apply]; exact map_smul _ r₀ _
    let d_val : freeProPTwo p := d
    have hcomm_mem : commElem d_val g₀ ∈ derivedSubgroup p := by
      rw [derivedSubgroup_eq_commutator_top]
      exact commElem_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
    have hsingle : r₀ • m = Additive.ofMul (QuotientGroup.mk ⟨commElem d_val g₀, hcomm_mem⟩) := by
      rw [hm_eq]; dsimp only [r₀]; rw [sub_smul, one_smul, moduleQuotientD1D2_of_smul]
      apply Additive.toMul.injective
      rw [toMul_sub, div_eq_mul_inv, toMul_ofMul, toMul_ofMul]
      change ((g₀ : AbelianQuot p) • (QuotientGroup.mk d : QuotientD1D2 p)) *
          (QuotientGroup.mk d : QuotientD1D2 p)⁻¹ =
        QuotientGroup.mk ⟨commElem d_val g₀, hcomm_mem⟩
      rw [smul_quotientD1D2_mk, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, QuotientGroup.eq]
      apply Subgroup.mem_subgroupOf.mpr
      have hconj : (conjD1 p g₀ d : freeProPTwo p) = g₀⁻¹ * d_val * g₀ := rfl
      have hid : ((conjD1 p g₀ d : freeProPTwo p) * d_val⁻¹)⁻¹ * commElem d_val g₀ =
          (commElem (conjD1 p g₀ d : freeProPTwo p) d_val⁻¹)⁻¹ := by
        rw [commElem_def, commElem_def, hconj]; group
      change ((conjD1 p g₀ d : freeProPTwo p) * d_val⁻¹)⁻¹ * commElem d_val g₀ ∈
        secondDerivedSubgroup p
      rw [hid]
      exact (secondDerivedSubgroup p).inv_mem (Subgroup.le_topologicalClosure _
        (commElem_mem_commutator (conjD1 p g₀ d).2 ((derivedSubgroup p).inv_mem d.2)))
    have hψm : (ψ_mul f : G) = θ d_val := by
      dsimp only [ψ_mul]; change (θ_M1_mul (Additive.toMul m) : G) = θ d_val
      rw [hm_eq, toMul_ofMul, hθ_M1_mk]; rfl
    dsimp only [ψ_mul]; rw [he_mul, hsingle, toMul_ofMul, hθ_M1_mk]
    change θ (commElem d_val g₀) = commElem (θ_M1_mul (Additive.toMul m) : G) (θ g₀)
    rw [hψm]; exact hθ_comm d_val g₀
  have hψ_X0 (f : MvPowerSeries (Fin 2) ℤ_[p]) :
      (ψ_mul (MvPowerSeries.X 0 * f) : G) = commElem (ψ_mul f : G) x := by
    have hx0 : iwasawaTwoMvPowerSeriesEquiv p
        (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p)
          ((genX p : freeProPTwo p) : AbelianQuot p) - 1) = MvPowerSeries.X 0 := by
      rw [map_sub, map_one, iwasawaTwoMvPowerSeriesEquiv_genX]; ring
    rw [← hx0, hψ_conj (genX p) f, hθX]
  have hψ_X1 (f : MvPowerSeries (Fin 2) ℤ_[p]) :
      (ψ_mul (MvPowerSeries.X 1 * f) : G) = commElem (ψ_mul f : G) y := by
    have hx1 : iwasawaTwoMvPowerSeriesEquiv p
        (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p)
          ((genY p : freeProPTwo p) : AbelianQuot p) - 1) = MvPowerSeries.X 1 := by
      rw [map_sub, map_one, iwasawaTwoMvPowerSeriesEquiv_genY]; ring
    rw [← hx1, hψ_conj (genY p) f, hθY]
  let I_K : Set (MvPowerSeries (Fin 2) ℤ_[p]) := {f | ψ_mul f = 1}
  have hdecomp (f : MvPowerSeries (Fin 2) ℤ_[p]) :
      f = MvPowerSeries.C (MvPowerSeries.constantCoeff f) +
        MvPowerSeries.X 0 * divVar 0 f + MvPowerSeries.X 1 * divVar 1 (zeroVarHom 0 f) := by
    have h0 := divVar_mul_X_add_zeroVarHom (0 : Fin 2) f
    have h1 := divVar_mul_X_add_zeroVarHom (1 : Fin 2) (zeroVarHom 0 f)
    have hconst_eq : zeroVarHom 1 (zeroVarHom 0 f) =
        MvPowerSeries.C (MvPowerSeries.constantCoeff f) := by
      ext d; rw [coeff_zeroVarHom, coeff_zeroVarHom, MvPowerSeries.coeff_C]
      by_cases hd0 : d = 0
      · subst hd0; simp [MvPowerSeries.coeff_zero_eq_constantCoeff]
      · simp only [hd0, ↓reduceIte]
        split_ifs with h1d h0d
        · exact absurd (by ext i; fin_cases i <;> simp [h0d, h1d]) hd0
        · rfl
        · rfl
    rw [hconst_eq] at h1
    calc f = divVar 0 f * MvPowerSeries.X 0 + zeroVarHom 0 f := h0.symm
      _ = divVar 0 f * MvPowerSeries.X 0 + (divVar 1 (zeroVarHom 0 f) * MvPowerSeries.X 1 +
            MvPowerSeries.C (MvPowerSeries.constantCoeff f)) := by congr 1; exact h1.symm
      _ = _ := by ring
  let commSub := commSubgroupA A hAcomm x y
  have hcommSub_closed : IsClosed (commSub : Set A) :=
    (twoGenCommSet_isClosed_of_isClosed A hA_closed x y).preimage continuous_subtype_val
  have hconst : ∀ f ∈ I_K, MvPowerSeries.constantCoeff f = 0 := fun f hf ↦ by
    by_contra hc
    let c := MvPowerSeries.constantCoeff f
    let q₀ := divVar 0 f; let q₁ := divVar 1 (zeroVarHom 0 f)
    have h1 : ψ_mul f = 1 := hf
    have hC_smul : MvPowerSeries.C c = c • (1 : MvPowerSeries (Fin 2) ℤ_[p]) :=
      Algebra.algebraMap_eq_smul_one c
    rw [hdecomp f] at h1
    change ψ_mul (MvPowerSeries.C c + MvPowerSeries.X 0 * q₀ + MvPowerSeries.X 1 * q₁) = 1 at h1
    rw [hψ_add, hψ_add, hC_smul, hψ_smul, hψ_one] at h1
    have heq_mul : hA_proP.padicPow ⟨commElem y x, huA⟩ c =
        ψ_mul (MvPowerSeries.X 0 * (-q₀)) * ψ_mul (MvPowerSeries.X 1 * (-q₁)) := by
      rw [mul_neg, hψ_neg, mul_neg, hψ_neg, mul_comm (ψ_mul (MvPowerSeries.X 0 * q₀))⁻¹,
        ← mul_inv_rev]
      exact eq_inv_of_mul_eq_one_left (by rw [← mul_assoc]; exact h1)
    have hpow_comm : (hA_proP.padicPow ⟨commElem y x, huA⟩ c : G) ∈
        twoGenCommSet (A : Set G) x y := by
      have hval := congrArg Subtype.val heq_mul
      rw [Subgroup.coe_mul, hψ_X0 (-q₀), hψ_X1 (-q₁)] at hval
      exact ⟨(ψ_mul (-q₀) : G), (ψ_mul (-q₀)).2, (ψ_mul (-q₁) : G), (ψ_mul (-q₁)).2, hval⟩
    let u₀ : ℤ_[p]ˣ := PadicInt.unitCoeff hc
    let k : ℕ := c.valuation
    let w : A := hA_proP.padicPow ⟨commElem y x, huA⟩ (u₀ : ℤ_[p])
    have hpow_eq : hA_proP.padicPow ⟨commElem y x, huA⟩ c = w ^ (p ^ k) := by
      dsimp only [c, u₀, k, w]
      conv_lhs => rw [PadicInt.unitCoeff_spec hc]
      rw [hA_proP.padicPow_mul, ← Nat.cast_pow]
      exact hA_proP.padicPow_natCast (hA_proP.padicPow ⟨commElem y x, huA⟩ (PadicInt.unitCoeff hc))
        (p ^ (MvPowerSeries.constantCoeff f).valuation)
    have hpeel : ∀ (m : ℕ) (z : A),
        ((z ^ (p ^ m) : A) : G) ∈ twoGenCommSet (A : Set G) x y →
        (z : G) ∈ twoGenCommSet (A : Set G) x y := fun m ↦ by
      induction m with
      | zero => intro z hz; simpa using hz
      | succ m ihm =>
        intro z hz; rw [pow_succ, pow_mul] at hz
        obtain ⟨b₁, hb₁, b₂, hb₂, hzp_eq⟩ :
            ((z ^ p ^ m : A) : G) ^ p ∈ twoGenCommSet (A : Set G) x y := by simpa using hz
        obtain ⟨c₁, hc₁, c₂, hc₂, hzc⟩ := hmod7 ((z ^ p ^ m : A) : G) (hAcar ▸ (z ^ p ^ m).2)
          ⟨b₁, hAcar ▸ hb₁, b₂, hAcar ▸ hb₂, hzp_eq⟩
        rw [← hAcar] at hc₁ hc₂; exact ihm z ⟨c₁, hc₁, c₂, hc₂, hzc⟩
    rw [hpow_eq] at hpow_comm
    have hu_mem : (⟨commElem y x, huA⟩ : A) ∈ commSub := by
      have hback := hA_proP.padicPow_mem hcommSub_closed
        (hpeel k w hpow_comm) ((u₀⁻¹ : ℤ_[p]ˣ) : ℤ_[p])
      rwa [hA_proP.padicPow_padicPow_inv] at hback
    obtain ⟨c₁, hc₁, c₂, hc₂, hu_eq⟩ := hu_mem
    have hcontra := hmod1 1 (hAcar ▸ A.one_mem) c₁ (hAcar ▸ hc₁) c₂ (hAcar ▸ hc₂)
    simp only [one_pow, one_mul] at hcontra; exact hcontra hu_eq
  have hsplit : ∀ f ∈ I_K, ∃ f₀ ∈ I_K, ∃ f₁ ∈ I_K,
      f = MvPowerSeries.X 0 * f₀ + MvPowerSeries.X 1 * f₁ := fun f hf ↦ by
    have hfeq := hdecomp f; rw [hconst f hf, map_zero, zero_add] at hfeq
    let q₀ := divVar 0 f; let q₁ := divVar 1 (zeroVarHom 0 f)
    have h1 : ψ_mul (MvPowerSeries.X 0 * q₀) * ψ_mul (MvPowerSeries.X 1 * q₁) = 1 := by
      rw [← hψ_add, ← hfeq]; exact hf
    have hcomm_xy : commElem (ψ_mul q₀ : G) x = commElem (ψ_mul (-q₁) : G) y := by
      have heq : ψ_mul (MvPowerSeries.X 0 * q₀) = ψ_mul (MvPowerSeries.X 1 * (-q₁)) := by
        rw [mul_neg, hψ_neg]; exact eq_inv_of_mul_eq_one_left h1
      have hval := congrArg Subtype.val heq; rwa [hψ_X0 q₀, hψ_X1 (-q₁)] at hval
    obtain ⟨c_G, hc_G, hq0_eq, hq1_eq⟩ := hmod6 (ψ_mul q₀ : G) (hAcar ▸ (ψ_mul q₀).2)
      (ψ_mul (-q₁) : G) (hAcar ▸ (ψ_mul (-q₁)).2) hcomm_xy
    rw [← hAcar] at hc_G
    obtain ⟨c, hc⟩ := hψ_surj ⟨c_G, hc_G⟩
    have hc_val : (ψ_mul c : G) = c_G := congrArg Subtype.val hc
    refine ⟨q₀ - MvPowerSeries.X 1 * c, ?_, q₁ + MvPowerSeries.X 0 * c, ?_, by rw [hfeq]; ring⟩
    · change ψ_mul (q₀ - MvPowerSeries.X 1 * c) = 1
      rw [hψ_sub, mul_inv_eq_one]; exact Subtype.ext <| by rw [hψ_X1 c, hc_val, hq0_eq]
    · change ψ_mul (q₁ + MvPowerSeries.X 0 * c) = 1
      rw [hψ_add, show ψ_mul q₁ = (ψ_mul (-q₁))⁻¹ by rw [← hψ_neg, neg_neg], inv_mul_eq_one]
      exact Subtype.ext <| by rw [hψ_X0 c, hc_val, hq1_eq]
  have hcoeff : ∀ (n : ℕ) (e : Fin 2 →₀ ℕ), e 0 + e 1 = n →
      ∀ f ∈ I_K, MvPowerSeries.coeff e f = 0 := fun n ↦ by
    induction n with
    | zero =>
      intro e he f hf
      have he0 : e = 0 := by ext i; fin_cases i <;> simp <;> omega
      subst he0; rw [MvPowerSeries.coeff_zero_eq_constantCoeff]; exact hconst f hf
    | succ n ih =>
      intro e he f hf
      obtain ⟨f₀, hf₀, f₁, hf₁, rfl⟩ := hsplit f hf
      rw [map_add, mul_comm (MvPowerSeries.X 0), mul_comm (MvPowerSeries.X 1),
        MvPowerSeries.X_def, MvPowerSeries.X_def,
        MvPowerSeries.coeff_mul_monomial, MvPowerSeries.coeff_mul_monomial, mul_one, mul_one]
      have h01 : (0 : Fin 2) ≠ 1 := by decide
      have ht0 : (if Finsupp.single 0 1 ≤ e then
          MvPowerSeries.coeff (e - Finsupp.single 0 1) f₀ else 0) = 0 := by
        split_ifs with hle
        · have h0 : 1 ≤ e 0 := by simpa using hle 0
          exact ih _ (by
            simp only [Finsupp.tsub_apply, Finsupp.single_apply, ite_true, ite_false, h01]
            omega) f₀ hf₀
        · rfl
      have ht1 : (if Finsupp.single 1 1 ≤ e then
          MvPowerSeries.coeff (e - Finsupp.single 1 1) f₁ else 0) = 0 := by
        split_ifs with hle
        · have h1 : 1 ≤ e 1 := by simpa using hle 1
          exact ih _ (by
            simp only [Finsupp.tsub_apply, Finsupp.single_apply, ite_true, ite_false, h01.symm]
            omega) f₁ hf₁
        · rfl
      rw [ht0, ht1, add_zero]
  intro w hw
  let d : derivedSubgroup p := ⟨w, hker_le hw⟩
  obtain ⟨f, hf⟩ := heM1_surj (Additive.ofMul (QuotientGroup.mk d))
  have hf_IK : f ∈ I_K := by
    change ψ_mul f = 1; dsimp only [ψ_mul]; rw [hf, toMul_ofMul, hθ_M1_mk]; exact Subtype.ext hw
  have hf0 : f = 0 := MvPowerSeries.ext fun e ↦ hcoeff (e 0 + e 1) e rfl f hf_IK
  have he0 : eM1 0 = 0 := by dsimp only [eM1]; rw [map_zero, map_zero]
  rw [hf0, he0] at hf
  exact Subgroup.mem_subgroupOf.mp
    ((QuotientGroup.eq_one_iff d).mp (Additive.ofMul.injective hf.symm))

end ReverseMeta

/-- **Reverse direction of Theorem `\ref{meta}` (`[M]`, Th. 1, `main.tex` lines 174–176)**:
every profinite group `G` realizing `metabelianFASentence p` is topologically isomorphic to
`FreeMetabelianProP p` (`F / D₂`). -/
theorem nonempty_continuousMulEquiv_freeMetabelianProP_of_realize
    {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G]
    (hG : let _ := TauCeti.Group.structureOfGroup G; G ⊨ metabelianFASentence p) :
    Nonempty (G ≃ₜ* FreeMetabelianProP p) := by
  obtain ⟨_, x, y, ⟨A, _, hAcar, hAcomm, huA, hcomm_all, _, htf, hcov_all, hind_val⟩,
    hmod0, hmod1, hmod2, hmod3, hmod4, _, hmod6, hmod7, _⟩ :=
    (realize_metabelianFASentence_iff p).mp hG
  have hA_closed : IsClosed (A : Set G) := by
    simpa [hAcar] using twoGenCommSet_isClosed_of_isClosed (⊤ : Subgroup G) isClosed_univ x y
  obtain ⟨hA_proP, hG_proP⟩ := isProP_of_metabelianFA hA_closed hAcar hAcomm huA hcomm_all
    hmod0 hmod1 hmod2 hmod3 hmod4
  have hgen : (Subgroup.closure ({x, y} : Set G)).topologicalClosure = ⊤ :=
    topologicalClosure_pair_eq_top_of_metabelianFA hG_proP hcov_all
  obtain ⟨θ, hθX, hθY, hθ_surj, hD_map, hsec_le, hker_le⟩ :=
    exists_surjective_hom_of_metabelianFA hG_proP hgen hA_closed hAcar hAcomm hcomm_all htf hind_val
  have hker_le_sec : θ.toMonoidHom.ker ≤ secondDerivedSubgroup p :=
    ker_le_secondDerived_of_metabelianFA hA_closed hAcar hAcomm huA hA_proP hmod1 hmod6 hmod7
      θ hθX hθY hD_map hsec_le hker_le
  let θBar : FreeMetabelianProP p →ₜ* G := θ.quotientLift (secondDerivedSubgroup p) hsec_le
  have hθBar_surj : Function.Surjective θBar := fun g ↦ by
    obtain ⟨w, rfl⟩ := hθ_surj g
    exact ⟨(w : FreeMetabelianProP p), ContinuousMonoidHom.quotientLift_mk θ _ hsec_le w⟩
  have hθBar_inj : Function.Injective θBar :=
    (MonoidHom.ker_eq_bot_iff (θBar : FreeMetabelianProP p →* G)).mp <| eq_bot_iff.mpr fun z hz ↦ by
      obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective z
      rw [MonoidHom.mem_ker] at hz; change θBar (w : FreeMetabelianProP p) = 1 at hz
      rw [ContinuousMonoidHom.quotientLift_mk] at hz
      exact (QuotientGroup.eq_one_iff w).mpr (hker_le_sec hz)
  let _ : CompactSpace (FreeMetabelianProP p) := Quotient.compactSpace
  let b := MulEquiv.ofBijective (θBar : FreeMetabelianProP p →* G) ⟨hθBar_inj, hθBar_surj⟩
  exact ⟨(b.toContinuousMulEquiv
    (fun _ ↦ (θBar.continuous.homeoOfEquivCompactToT2 (f := b.toEquiv)).isOpen_preimage)).symm⟩

end Papers.arxiv_2505_04816
