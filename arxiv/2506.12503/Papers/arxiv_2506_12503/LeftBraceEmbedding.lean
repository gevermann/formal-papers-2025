module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Castelli, "One-generator skew braces
   and indecomposable set-theoretic solutions to the Yang-Baxter equation", arXiv:2506.12503v1,
   https://arxiv.org/abs/2506.12503v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2506_12503/README.md.
-/

public import Papers.arxiv_2506_12503.PermutationBrace

/-!
# One-Generator Left Braces and Cycle Bases

This module formalizes the remaining theorems of Section 4.1 (`One generator braces and cycle sets`)
of Marco Castelli, *One-generator skew braces and indecomposable set-theoretic solutions to the
Yang--Baxter equation*, together with infinite counterexamples showing the necessity of finiteness
for the finite-left-brace embedding characterizations, proving all results under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2506_12503.isGenerator_iff_image_closure_eq`: invariance of single-element
  generation under injective cycle set homomorphisms into a left brace.
- `Papers.arxiv_2506_12503.isOneGeneratorCycleSet_iff_exists_brace`: characterization of
  single-element generation in a finite non-degenerate cycle set via embeddings into one-generator
  finite left braces.
- `Papers.arxiv_2506_12503.isIrreducibleCycleSet_iff_exists_brace_all_oneGen`: characterization of
  irreducible non-degenerate finite cycle sets via transitive cycle bases whose elements all
  generate the ambient finite left brace.
- `Papers.arxiv_2506_12503.isOneGeneratorLeftBrace_iff_exists_oneGen_cycleBase`: correspondence
  between finite one-generator left braces and transitive cycle bases that are one-generator
  $q$-cycle sets.
- `Papers.arxiv_2506_12503.zShiftCycleSet`,
  `Papers.arxiv_2506_12503.isGenerator_zShiftCycleSet`,
  `Papers.arxiv_2506_12503.isIrreducible_zShiftCycleSet`: infinite shift cycle set on
  $\mathbb{Z}$, generation by every element, and irreducibility.
- `Papers.arxiv_2506_12503.counterexample_thm4_2_without_finite`,
  `Papers.arxiv_2506_12503.counterexample_thm4_5_without_finite`: standard-axiom counterexamples
  refuting the un-finitized finite-left-brace embedding equivalences.
-/

@[expose] public section

namespace Papers.arxiv_2506_12503

open YangBaxter YangBaxter.QCycleSet SkewLeftBrace

/-! ### One-Generator and Irreducible Cycle Sets vs. Left Braces -/

section BraceCycleSetCorrespondences

private lemma closure_conj_mem_brace {α β : Type*} (f : α → β)
    {S : Set (Equiv.Perm α)} {G : Subgroup (Equiv.Perm β)}
    (hgen : ∀ s ∈ S, ∃ g ∈ G, ∀ a : α, g (f a) = f (s a))
    {k : Equiv.Perm α} (hk : k ∈ Subgroup.closure S) :
    ∃ g ∈ G, ∀ a : α, g (f a) = f (k a) := by
  refine Subgroup.closure_induction hgen ⟨1, one_mem _, fun _ ↦ rfl⟩ ?_ ?_ hk
  · rintro _ _ _ _ ⟨g₁, hg₁, eq₁⟩ ⟨g₂, hg₂, eq₂⟩
    exact ⟨g₁ * g₂, mul_mem hg₁ hg₂, fun a ↦ by
      simp only [Equiv.Perm.coe_mul, Function.comp_apply, eq₂, eq₁]⟩
  · rintro k₁ _ ⟨g₁, hg₁, eq₁⟩
    refine ⟨g₁⁻¹, inv_mem hg₁, fun a ↦ ?_⟩; apply g₁.injective
    rw [Equiv.Perm.inv_def, g₁.apply_symm_apply, eq₁, Equiv.Perm.inv_def, k₁.apply_symm_apply]

private lemma cycleSet_isIndecomposable_iff_qCycleSet {X : Type*} [CycleSet X] :
    @QCycleSet.IsIndecomposable X (CycleSet.toQCycleSet X) (CycleSet.isRegular_toQCycleSet X) ↔
      CycleSet.IsIndecomposable X := by
  let instQ := CycleSet.toQCycleSet X; let instR := CycleSet.isRegular_toQCycleSet X
  have hpg : @QCycleSet.permGroup X instQ instR = CycleSet.permGroup X := by
    rw [CycleSet.permGroup_def]
    refine le_antisymm ((Subgroup.closure_le _).mpr ?_) ((Subgroup.closure_le _).mpr ?_)
    · rintro _ (⟨x, rfl⟩ | ⟨x, rfl⟩)
      · exact CycleSet.sigma_mem_permGroup x
      · have hdel : @QCycleSet.delta X instQ instR x = CycleSet.sigma x := Equiv.ext fun _ ↦ rfl
        rw [hdel]; exact CycleSet.sigma_mem_permGroup x
    · rintro _ ⟨x, rfl⟩; exact @QCycleSet.sigma_mem_permGroup X instQ instR x
  constructor
  · rintro ⟨hne, hpart⟩
    have htrans := (@QCycleSet.isIndecomposable_iff_pretransitive X instQ instR hne).mp ⟨hne, hpart⟩
    rw [hpg] at htrans; exact ⟨hne, htrans⟩
  · rintro ⟨hne, htrans⟩
    rw [@QCycleSet.isIndecomposable_iff_pretransitive X instQ instR hne, hpg]; exact htrans

private lemma leftBrace_map_colon_and_delta_symm {X B : Type*} [CycleSet X] [LeftBrace B]
    (ι : CycleSetHom X B) (a b : X) :
    @QCycleSet.colon B (SkewLeftBrace.instQCycleSet B) (ι a) (ι b) = ι (CycleSet.sigma a b) ∧
    @QCycleSet.delta B (SkewLeftBrace.instQCycleSet B)
      (SkewLeftBrace.instIsRegular B) (ι a) (ι ((CycleSet.sigma a).symm b)) = ι b := by
  refine ⟨?_, ?_⟩
  · rw [← LeftBrace.toQCycleSet_eq_instQCycleSet B]; exact (ι.map_sigma a b).symm
  · change (ι a)⁻¹ * ι ((CycleSet.sigma a).symm b) - (ι a)⁻¹ = ι b
    rw [sub_eq_add_neg, add_comm]
    exact ι.map_sigma_symm a b ▸ (LeftBrace.sigmaPerm (ι a)).apply_symm_apply (ι b)

/-- An element $x$ of a cycle set $X$ generates $X$ if and only if $\iota(x)$ generates the image
sub-$q$-cycle set $\iota(X)$ inside a left brace $B$. -/
theorem isGenerator_iff_image_closure_eq {X B : Type*} [CycleSet X] [LeftBrace B]
    (ι : CycleSetHom X B) (hinj : Function.Injective ι) (S : SubQCycleSet B)
    (hS : (S : Set B) = Set.range ι) (x : X) :
    @isGeneratorQCycleSet X (CycleSet.toQCycleSet X) (CycleSet.isRegular_toQCycleSet X) x ↔
      SubQCycleSet.closure ({ι x} : Set B) = S := by
  let instQX := CycleSet.toQCycleSet X; let instRX := CycleSet.isRegular_toQCycleSet X
  have himg_mem : ∀ u : X, ι u ∈ S := fun u ↦ (Set.ext_iff.mp hS _).mpr ⟨u, rfl⟩
  let comap : SubQCycleSet B → @SubQCycleSet X instQX instRX := fun T ↦
    { carrier := ι ⁻¹' (T : Set B)
      sigma_mem' := fun {a b} ha hb ↦ by
        change ι (CycleSet.sigma a b) ∈ T; rw [ι.map_sigma]; exact T.sigma_mem ha hb
      colon_mem' := fun {a b} ha hb ↦ by
        change ι (CycleSet.sigma a b) ∈ T
        rw [← (leftBrace_map_colon_and_delta_symm ι a b).1]; exact T.colon_mem ha hb
      sigma_symm_mem' := fun {a b} ha hb ↦ by
        change ι ((CycleSet.sigma a).symm b) ∈ T
        rw [ι.map_sigma_symm]
        exact T.sigma_symm_mem ha hb
      delta_symm_mem' := fun {a b} ha hb ↦ by
        have hsym : (@QCycleSet.delta B (SkewLeftBrace.instQCycleSet B)
            (SkewLeftBrace.instIsRegular B) (ι a)).symm (ι b) =
            ι ((CycleSet.sigma a).symm b) :=
          (@QCycleSet.delta B (SkewLeftBrace.instQCycleSet B)
            (SkewLeftBrace.instIsRegular B) (ι a)).injective
            (by rw [Equiv.apply_symm_apply, (leftBrace_map_colon_and_delta_symm ι a b).2])
        have hdel_eq : (@QCycleSet.delta X instQX instRX a).symm b =
            (CycleSet.sigma a).symm b :=
          (@QCycleSet.delta X instQX instRX a).injective
            (by rw [Equiv.apply_symm_apply]; exact ((CycleSet.sigma a).apply_symm_apply b).symm)
        change ι ((@QCycleSet.delta X instQX instRX a).symm b) ∈ T
        rw [hdel_eq, ← hsym]
        exact T.delta_symm_mem ha hb }
  constructor
  · intro hx
    let T := SubQCycleSet.closure ({ι x} : Set B)
    have hcl_le : T ≤ S := SubQCycleSet.closure_le.mpr (Set.singleton_subset_iff.mpr (himg_mem x))
    have htop_comap : (⊤ : @SubQCycleSet X instQX instRX) ≤ comap T :=
      hx ▸ (@SubQCycleSet.closure_le X instQX instRX {x} (comap T)).mpr
        (Set.singleton_subset_iff.mpr (SubQCycleSet.subset_closure (Set.mem_singleton (ι x))))
    refine le_antisymm hcl_le fun b hb ↦ ?_
    obtain ⟨u, rfl⟩ := (Set.ext_iff.mp hS b).mp hb
    exact htop_comap (@SubQCycleSet.mem_top X instQX instRX u)
  · intro hcl
    let C := @SubQCycleSet.closure X instQX instRX {x}
    let imgC : SubQCycleSet B :=
      { carrier := ι '' (C : Set X)
        sigma_mem' := by
          rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
          exact ⟨CycleSet.sigma a b, C.sigma_mem ha hb, ι.map_sigma a b⟩
        colon_mem' := by
          rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
          exact ⟨CycleSet.sigma a b, C.colon_mem ha hb,
            (leftBrace_map_colon_and_delta_symm ι a b).1.symm⟩
        sigma_symm_mem' := by
          rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
          exact ⟨(CycleSet.sigma a).symm b, C.sigma_symm_mem ha hb, ι.map_sigma_symm a b⟩
        delta_symm_mem' := by
          rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
          have hdel_eq : (CycleSet.sigma a).symm b =
              (@QCycleSet.delta X instQX instRX a).symm b :=
            (@QCycleSet.delta X instQX instRX a).injective
              (by rw [Equiv.apply_symm_apply]; exact (CycleSet.sigma a).apply_symm_apply b)
          have hmem : (CycleSet.sigma a).symm b ∈ (C : Set X) :=
            hdel_eq ▸ C.delta_symm_mem ha hb
          exact ⟨(CycleSet.sigma a).symm b, hmem,
            (@QCycleSet.delta B (SkewLeftBrace.instQCycleSet B)
              (SkewLeftBrace.instIsRegular B) (ι a)).injective
              (by rw [Equiv.apply_symm_apply, (leftBrace_map_colon_and_delta_symm ι a b).2])⟩ }
    have hx_img : ι x ∈ imgC :=
      ⟨x, @SubQCycleSet.subset_closure X instQX instRX {x} x (Set.mem_singleton x), rfl⟩
    have hS_le : S ≤ imgC := hcl ▸ SubQCycleSet.closure_le.mpr (Set.singleton_subset_iff.mpr hx_img)
    exact @SubQCycleSet.ext X instQX instRX C ⊤ fun u ↦
      ⟨fun _ ↦ @SubQCycleSet.mem_top X instQX instRX u, fun _ ↦ by
        obtain ⟨a, ha, hau⟩ := hS_le (himg_mem u); exact hinj hau ▸ ha⟩

private lemma orbit_permGroup_eq_range_lambdaFun {B : Type*} [LeftBrace B] (x : B) :
    MulAction.orbit (QCycleSet.permGroup B) x =
      {b : B | ∃ a : B, LeftBrace.lambdaFun a x = b} := by
  ext b; simp only [MulAction.mem_orbit_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨g, hg⟩, rfl⟩; change ∃ a : B, LeftBrace.lambdaFun a x = g x
    suffices h : ∀ z : B, ∃ a : B, g z = LeftBrace.lambdaFun a z by
      obtain ⟨a, ha⟩ := h x; exact ⟨a, ha.symm⟩
    refine Subgroup.closure_induction ?_ (fun z ↦ ⟨0, (LeftBrace.lambdaFun_zero_left z).symm⟩)
      ?_ ?_ hg
    · rintro _ (⟨a, rfl⟩ | ⟨a, rfl⟩) z
      · exact ⟨a⁻¹, rfl⟩
      · refine ⟨a⁻¹, ?_⟩; change a⁻¹ * z - a⁻¹ = -a⁻¹ + a⁻¹ * z; rw [sub_eq_add_neg, add_comm]
    · intro g₁ g₂ _ _ ih₁ ih₂ z
      obtain ⟨a₂, ha₂⟩ := ih₂ z; obtain ⟨a₁, ha₁⟩ := ih₁ (LeftBrace.lambdaFun a₂ z)
      exact ⟨a₁ * a₂, by simp only [Equiv.Perm.coe_mul, Function.comp_apply, ha₂, ha₁,
        LeftBrace.lambdaFun_mul]⟩
    · intro g₁ _ ih z
      obtain ⟨a, ha⟩ := ih (g₁⁻¹ z); refine ⟨a⁻¹, ?_⟩
      have h1 : LeftBrace.lambdaFun a⁻¹ (g₁ (g₁⁻¹ z)) = g₁⁻¹ z := by
        rw [ha, ← LeftBrace.lambdaFun_mul, inv_mul_cancel, LeftBrace.lambdaFun_one]
      have h2 : g₁ (g₁⁻¹ z) = z := by rw [Equiv.Perm.inv_def, g₁.apply_symm_apply]
      rw [h2] at h1; exact h1.symm
  · rintro ⟨a, rfl⟩
    refine ⟨⟨QCycleSet.sigma a⁻¹, QCycleSet.sigma_mem_permGroup B a⁻¹⟩, ?_⟩
    change LeftBrace.lambdaFun a⁻¹⁻¹ x = LeftBrace.lambdaFun a x; rw [inv_inv]

/-- An element $x$ of a finite cycle set $X$ generates $X$ if and only if $X$ embeds
as the $\lambda$-orbit of $x$ in a finite one-generator left brace generated by $x$. -/
theorem isOneGeneratorCycleSet_iff_exists_brace {X : Type*} [CycleSet X]
    [Finite X] (x : X) :
    @isGeneratorQCycleSet X (CycleSet.toQCycleSet X) (CycleSet.isRegular_toQCycleSet X) x ↔
      ∃ (B : Type _) (_ : LeftBrace B) (_ : Finite B) (ι : CycleSetHom X B),
        Function.Injective ι ∧
        Set.range ι = {b : B | ∃ a : B, LeftBrace.lambdaFun a (ι x) = b} ∧
        isGeneratorSkewBrace (ι x) := by
  have : CycleSet.IsNondegenerate X := cycleSet_isNondegenerate_of_finite X
  constructor
  · intro hx
    let instQX := CycleSet.toQCycleSet X; let instRX := CycleSet.isRegular_toQCycleSet X
    have hC_ind := isIndecomposable_closure_singleton (X := X) x
    have htop_ind : @QCycleSet.IsIndecomposable X instQX instRX := by
      let C := @SubQCycleSet.closure X instQX instRX {x}
      have hne : Nonempty X := ⟨x⟩
      rw [@QCycleSet.isIndecomposable_iff_pretransitive X instQX instRX hne,
        MulAction.isPretransitive_iff]
      intro u v
      have hneC : Nonempty C :=
        ⟨⟨x, @SubQCycleSet.subset_closure X instQX instRX {x} x (Set.mem_singleton x)⟩⟩
      have huC : u ∈ C := by
        change u ∈ @SubQCycleSet.closure X instQX instRX {x}
        rw [hx]; exact @SubQCycleSet.mem_top X instQX instRX u
      have hvC : v ∈ C := by
        change v ∈ @SubQCycleSet.closure X instQX instRX {x}
        rw [hx]; exact @SubQCycleSet.mem_top X instQX instRX v
      have htransC := (@QCycleSet.isIndecomposable_iff_pretransitive C (subQCycleSetInst C)
        (subQCycleSetRegular C) hneC).mp hC_ind
      obtain ⟨g, hg⟩ := (MulAction.isPretransitive_iff _ C).mp htransC ⟨u, huC⟩ ⟨v, hvC⟩
      obtain ⟨h, hh, hhu⟩ := closure_conj_mem_brace (Subtype.val : C → X)
        (G := @QCycleSet.permGroup X instQX instRX) (by
          rintro _ (⟨a, rfl⟩ | ⟨a, rfl⟩)
          · exact ⟨@QCycleSet.sigma X instQX a.1,
              @QCycleSet.sigma_mem_permGroup X instQX instRX a.1, fun _ ↦ rfl⟩
          · exact ⟨@QCycleSet.delta X instQX instRX a.1,
              @QCycleSet.delta_mem_permGroup X instQX instRX a.1, fun _ ↦ rfl⟩) g.2
      exact ⟨⟨h, hh⟩, (hhu ⟨u, huC⟩).trans (congr_arg Subtype.val hg)⟩
    obtain ⟨B, instLB, instFin, ι, hinj, htcb⟩ :=
      exists_leftBrace_transitiveCycleBase (cycleSet_isIndecomposable_iff_qCycleSet.mp htop_ind)
    let S : SubQCycleSet B := htcb.toSubQCycleSet
    have hcl_S : SubQCycleSet.closure ({ι x} : Set B) = S :=
      (isGenerator_iff_image_closure_eq ι hinj S rfl x).mp hx
    have hgen_B : isGeneratorSkewBrace (ι x) :=
      (oneGenSkewBrace_element_iff S htcb.isIndecomposable ⟨x, rfl⟩).mpr ⟨htcb, hcl_S⟩
    have hrange : Set.range ι = {b : B | ∃ a : B, LeftBrace.lambdaFun a (ι x) = b} := by
      obtain ⟨_, ⟨b₀, _, horb⟩, _⟩ := htcb
      have horb_x : Set.range ι = MulAction.orbit (QCycleSet.permGroup B) (ι x) := by
        obtain ⟨g, hg⟩ := (horb ▸ (⟨x, rfl⟩ : ι x ∈ Set.range ι) :
          ι x ∈ MulAction.orbit (QCycleSet.permGroup B) b₀)
        rw [horb, ← hg, MulAction.orbit_smul]
      rw [horb_x, orbit_permGroup_eq_range_lambdaFun]
    exact ⟨B, instLB, instFin, ι, hinj, hrange, hgen_B⟩
  · rintro ⟨B, instLB, instFin, ι, hinj, hrange, hgen⟩
    have hrange_orb : Set.range ι = MulAction.orbit (QCycleSet.permGroup B) (ι x) :=
      hrange.trans (orbit_permGroup_eq_range_lambdaFun (ι x)).symm
    have htcb : IsTransitiveCycleBase (Set.range ι) :=
      hrange_orb ▸ isTransitiveCycleBase_orbit_of_generator hgen
    let S : SubQCycleSet B := htcb.toSubQCycleSet
    obtain ⟨_, hcl⟩ := (oneGenSkewBrace_element_iff S htcb.isIndecomposable ⟨x, rfl⟩).mp hgen
    exact (isGenerator_iff_image_closure_eq ι hinj S rfl x).mpr hcl

/-- A non-empty finite cycle set $X$ is irreducible if and only if there is a finite
left brace $B$ into which $X$ embeds such that $X = \{\lambda_b(x) \mid b \in B\}$ and $B = B(x)$
for all $x \in X$. -/
theorem isIrreducibleCycleSet_iff_exists_brace_all_oneGen {X : Type*} [CycleSet X]
    [Finite X] [Nonempty X] :
    @IsIrreducibleQCycleSet X (CycleSet.toQCycleSet X) (CycleSet.isRegular_toQCycleSet X) ↔
      ∃ (B : Type _) (_ : LeftBrace B) (_ : Finite B) (ι : CycleSetHom X B),
        Function.Injective ι ∧
        (∀ x : X, Set.range ι = {b : B | ∃ a : B, LeftBrace.lambdaFun a (ι x) = b}) ∧
        ∀ x : X, isGeneratorSkewBrace (ι x) := by
  have : CycleSet.IsNondegenerate X := cycleSet_isNondegenerate_of_finite X
  let instQX := CycleSet.toQCycleSet X; let instRX := CycleSet.isRegular_toQCycleSet X
  constructor
  · intro hirr
    have hq_ind : @QCycleSet.IsIndecomposable X instQX instRX := by
      by_contra hdec; exact not_isIrreducible_of_not_isIndecomposable hdec hirr
    obtain ⟨B, instLB, instFin, ι, hinj, htcb⟩ :=
      exists_leftBrace_transitiveCycleBase (cycleSet_isIndecomposable_iff_qCycleSet.mp hq_ind)
    let S : SubQCycleSet B := htcb.toSubQCycleSet
    have hrange : ∀ x : X, Set.range ι = {b : B | ∃ a : B, LeftBrace.lambdaFun a (ι x) = b} := by
      intro x
      obtain ⟨_, ⟨b₀, _, horb⟩, _⟩ := htcb
      have horb_x : Set.range ι = MulAction.orbit (QCycleSet.permGroup B) (ι x) := by
        obtain ⟨g, hg⟩ := (horb ▸ (⟨x, rfl⟩ : ι x ∈ Set.range ι) :
          ι x ∈ MulAction.orbit (QCycleSet.permGroup B) b₀)
        rw [horb, ← hg, MulAction.orbit_smul]
      rw [horb_x, orbit_permGroup_eq_range_lambdaFun]
    refine ⟨B, instLB, instFin, ι, hinj, hrange, fun x ↦ ?_⟩
    have hx_gen : @isGeneratorQCycleSet X instQX instRX x :=
      (@isIrreducible_iff_forall_closure_singleton X instQX instRX).mp hirr x
    exact (oneGenSkewBrace_element_iff S htcb.isIndecomposable ⟨x, rfl⟩).mpr
      ⟨htcb, (isGenerator_iff_image_closure_eq ι hinj S rfl x).mp hx_gen⟩
  · rintro ⟨B, instLB, instFin, ι, hinj, hrange, hall⟩
    obtain ⟨x₀⟩ := ‹Nonempty X›
    have hrange_orb : Set.range ι = MulAction.orbit (QCycleSet.permGroup B) (ι x₀) :=
      (hrange x₀).trans (orbit_permGroup_eq_range_lambdaFun (ι x₀)).symm
    have htcb : IsTransitiveCycleBase (Set.range ι) :=
      hrange_orb ▸ isTransitiveCycleBase_orbit_of_generator (hall x₀)
    let S : SubQCycleSet B := htcb.toSubQCycleSet
    rw [@isIrreducible_iff_forall_closure_singleton X instQX instRX]
    intro x
    obtain ⟨_, hcl⟩ := (oneGenSkewBrace_element_iff S htcb.isIndecomposable ⟨x, rfl⟩).mp (hall x)
    exact (isGenerator_iff_image_closure_eq ι hinj S rfl x).mpr hcl

/-- A finite left brace $B$ is one-generator if and only if $B$ admits a transitive cycle base that
is a one-generator $q$-cycle set. -/
theorem isOneGeneratorLeftBrace_iff_exists_oneGen_cycleBase (B : Type*) [LeftBrace B] [Finite B] :
    isOneGeneratorSkewBrace B ↔
      ∃ X : SubQCycleSet B, IsTransitiveCycleBase (X : Set B) ∧
        @isOneGeneratorQCycleSet X (subQCycleSetInst X) (subQCycleSetRegular X) := by
  constructor
  · rintro ⟨x, hx⟩
    have htcb := isTransitiveCycleBase_orbit_of_generator hx
    let X : SubQCycleSet B := htcb.toSubQCycleSet
    exact ⟨X, (oneGenSkewBrace_iff_transitiveCycleBase_oneGen X htcb.isIndecomposable).mp
      ⟨x, MulAction.mem_orbit_self x, hx⟩⟩
  · rintro ⟨X, htcb, hone⟩
    have hX_eq : htcb.toSubQCycleSet = X := SubQCycleSet.ext fun _ ↦ Iff.rfl
    obtain ⟨x, _, hx⟩ := (oneGenSkewBrace_iff_transitiveCycleBase_oneGen X
      (hX_eq ▸ htcb.isIndecomposable)).mpr ⟨htcb, hone⟩
    exact ⟨x, hx⟩

end BraceCycleSetCorrespondences

/-! ### Necessity of Finiteness: Infinite Shift Cycle Set Counterexample -/

section InfiniteCounterexamples

/-- Infinite shift cycle set on $\mathbb{Z}$ given by $x \cdot y = y + 1$. -/
@[instance_reducible]
def zShiftCycleSet : CycleSet ℤ where
  sigma _ := Equiv.addRight 1
  cycle_eq _ _ _ := rfl

private lemma zShiftCycleSet_sigma_apply (x y : ℤ) :
    @CycleSet.sigma ℤ zShiftCycleSet x y = y + 1 := rfl

private lemma zShiftCycleSet_sigma_symm_apply (x y : ℤ) :
    (@CycleSet.sigma ℤ zShiftCycleSet x).symm y = y - 1 := by
  have h := (@CycleSet.sigma ℤ zShiftCycleSet x).apply_symm_apply y
  rw [zShiftCycleSet_sigma_apply] at h
  omega

/-- Every integer $x \in \mathbb{Z}$ generates the infinite shift cycle set `zShiftCycleSet`. -/
theorem isGenerator_zShiftCycleSet (x : ℤ) :
    @isGeneratorQCycleSet ℤ (@CycleSet.toQCycleSet ℤ zShiftCycleSet)
      (@CycleSet.isRegular_toQCycleSet ℤ zShiftCycleSet) x := by
  let instQ := @CycleSet.toQCycleSet ℤ zShiftCycleSet
  let instR := @CycleSet.isRegular_toQCycleSet ℤ zShiftCycleSet
  let S : @SubQCycleSet ℤ instQ instR := @SubQCycleSet.closure ℤ instQ instR {x}
  have hx : x ∈ S := @SubQCycleSet.subset_closure ℤ instQ instR {x} x (Set.mem_singleton x)
  have hadd : ∀ n : ℕ, x + (n : ℤ) ∈ S := by
    intro n
    induction n with
    | zero => simpa only [Nat.cast_zero, add_zero] using hx
    | succ n ih =>
      have hstep : @QCycleSet.sigma ℤ instQ x (x + (n : ℤ)) ∈ S := S.sigma_mem hx ih
      change @CycleSet.sigma ℤ zShiftCycleSet x (x + (n : ℤ)) ∈ S at hstep
      rw [zShiftCycleSet_sigma_apply] at hstep
      simpa only [Nat.cast_succ, add_assoc] using hstep
  have hsub : ∀ n : ℕ, x - (n : ℤ) ∈ S := by
    intro n
    induction n with
    | zero => simpa only [Nat.cast_zero, sub_zero] using hx
    | succ n ih =>
      have hstep : (@QCycleSet.sigma ℤ instQ x).symm (x - (n : ℤ)) ∈ S :=
        S.sigma_symm_mem hx ih
      change (@CycleSet.sigma ℤ zShiftCycleSet x).symm (x - (n : ℤ)) ∈ S at hstep
      rw [zShiftCycleSet_sigma_symm_apply] at hstep
      have heq : x - ((n + 1 : ℕ) : ℤ) = x - (n : ℤ) - 1 := by push_cast; ring
      rwa [heq]
  refine @SubQCycleSet.ext ℤ instQ instR S ⊤ fun z ↦
    ⟨fun _ ↦ @SubQCycleSet.mem_top ℤ instQ instR z, fun _ ↦ ?_⟩
  rcases le_or_gt x z with hle | hlt
  · have hn := Int.toNat_of_nonneg (sub_nonneg.mpr hle)
    have hz : z = x + ((z - x).toNat : ℤ) := by omega
    rw [hz]
    exact hadd (z - x).toNat
  · have hn := Int.toNat_of_nonneg (sub_nonneg.mpr (le_of_lt hlt))
    have hz : z = x - ((x - z).toNat : ℤ) := by omega
    rw [hz]
    exact hsub (x - z).toNat

/-- The infinite shift cycle set `zShiftCycleSet` on $\mathbb{Z}$ is irreducible. -/
theorem isIrreducible_zShiftCycleSet :
    @IsIrreducibleQCycleSet ℤ (@CycleSet.toQCycleSet ℤ zShiftCycleSet)
      (@CycleSet.isRegular_toQCycleSet ℤ zShiftCycleSet) :=
  (@isIrreducible_iff_forall_closure_singleton ℤ (@CycleSet.toQCycleSet ℤ zShiftCycleSet)
    (@CycleSet.isRegular_toQCycleSet ℤ zShiftCycleSet)).mpr isGenerator_zShiftCycleSet

/-- Counterexample refuting the un-finitized single-element brace embedding characterization:
without finiteness, an infinite cycle set generated by a single element need not embed into a
finite left brace. -/
theorem counterexample_thm4_2_without_finite :
    ¬ (∀ (X : Type) [CycleSet X] (x : X),
      @isGeneratorQCycleSet X (CycleSet.toQCycleSet X) (CycleSet.isRegular_toQCycleSet X) x ↔
        ∃ (B : Type) (_ : LeftBrace B) (_ : Finite B) (ι : CycleSetHom X B),
          Function.Injective ι ∧
          Set.range ι = {b : B | ∃ a : B, LeftBrace.lambdaFun a (ι x) = b} ∧
          isGeneratorSkewBrace (ι x)) := by
  intro h
  obtain ⟨_, _, _, ι, hinj, _, _⟩ := (@h ℤ zShiftCycleSet 0).mp (isGenerator_zShiftCycleSet 0)
  have : Finite ℤ := Finite.of_injective ι hinj
  exact not_finite ℤ

/-- Counterexample refuting the un-finitized irreducible brace embedding characterization:
without finiteness, a non-empty irreducible cycle set need not embed into a finite left brace. -/
theorem counterexample_thm4_5_without_finite :
    ¬ (∀ (X : Type) [CycleSet X] [Nonempty X],
      @IsIrreducibleQCycleSet X (CycleSet.toQCycleSet X) (CycleSet.isRegular_toQCycleSet X) ↔
        ∃ (B : Type) (_ : LeftBrace B) (_ : Finite B) (ι : CycleSetHom X B),
          Function.Injective ι ∧
          (∀ x : X, Set.range ι = {b : B | ∃ a : B, LeftBrace.lambdaFun a (ι x) = b}) ∧
          ∀ x : X, isGeneratorSkewBrace (ι x)) := by
  intro h
  obtain ⟨_, _, _, ι, hinj, _, _⟩ := (@h ℤ zShiftCycleSet ⟨0⟩).mp isIrreducible_zShiftCycleSet
  have : Finite ℤ := Finite.of_injective ι hinj
  exact not_finite ℤ

end InfiniteCounterexamples

end Papers.arxiv_2506_12503
