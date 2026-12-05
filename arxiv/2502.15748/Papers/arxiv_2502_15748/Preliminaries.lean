module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reza Ameri, Behnam Afshar, "Zariski
   topology of (Krasner) hyperrings", arXiv:2502.15748 (v1), https://arxiv.org/abs/2502.15748.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Hyperstructure.Fundamental
public import PaperLib.Algebra.Hyperstructure.Localization
public import PaperLib.Algebra.Hyperstructure.Spectrum
public import Mathlib.Topology.Irreducible

/-!
# Section 2: Preliminaries on Krasner Hyperrings, Hyperideals, and Topological Spaces

This module formalizes Section 2 (`\label{sec2}`) of Reza Ameri and Behnam Afshar,
*Zariski topology of (Krasner) hyperrings* (`arXiv:2502.15748v1`), linking the paper's
definitions and background propositions directly to the canonical `PaperLib` carriers
`CommKrasnerHyperring`, `KrasnerHyperfield`, `IsKrasnerDomain`, `Hyperideal`, `UnitalKrasnerHom`,
`StronglyRegularRel`, and `KrasnerSpectrum`.
-/

@[expose] public section

namespace Papers.arxiv_2502_15748

universe u v

section HyperringFoundations
variable {R : Type u} [CommKrasnerHyperring R]

/-- Definition `\ref{ii-1}` (part 1): A subset `I` of a Krasner hyperring `R` is a left (resp.
right) hyperideal if it is an additive subhypergroup closed under left (resp. right)
multiplication by `R`. In a commutative Krasner hyperring, left, right, and two-sided
hyperideals coincide with `Hyperideal R`. -/
theorem def2_1_leftHyperideal_iff_hyperideal (I : Set R) :
    (∃ L : LeftHyperideal R, (L : Set R) = I) ↔ ∃ J : Hyperideal R, (J : Set R) = I := by
  refine ⟨fun ⟨L, hL⟩ ↦ ?_, fun ⟨J, hJ⟩ ↦
    ⟨LeftHyperideal.mk J.toAddSubhypergroup (fun r _ ha ↦ J.mul_left_mem r ha), hJ⟩⟩
  refine ⟨Hyperideal.mk L.toAddSubhypergroup (fun r _ ha ↦ L.mul_left_mem r ha)
    (fun {a} r ha ↦ mul_comm a r ▸ L.mul_left_mem r ha), hL⟩

/-- Definition `\ref{ii-1}` (part 2): Maximal hyperideals (`Hyperideal.IsMaximal`) are proper
hyperideals maximal with respect to inclusion, and prime hyperideals (`Hyperideal.IsPrime`) are
proper hyperideals `P` such that `A * B ≤ P → A ≤ P ∨ B ≤ P`. -/
theorem def2_1_prime_maximal_specs (P M : Hyperideal R) :
    (M.IsMaximal ↔ M ≠ ⊤ ∧ ∀ J : Hyperideal R, M < J → J = ⊤) ∧
      (P.IsPrime ↔ P ≠ ⊤ ∧ ∀ ⦃A B : Hyperideal R⦄, A * B ≤ P → A ≤ P ∨ B ≤ P) :=
  ⟨⟨fun h ↦ ⟨h.1, h.2⟩, fun h ↦ ⟨h.1, h.2⟩⟩, ⟨fun h ↦ ⟨h.1, h.2⟩, fun h ↦ ⟨h.1, h.2⟩⟩⟩

/-- Lemma `\ref{ii-2}`: A nonempty subset `I` of a commutative Krasner hyperring `R` is the
carrier of a hyperideal if and only if `a - b ⊆ I` (i.e. `HyperAdd.hadd a (-b) ⊆ I`) and
`r * a ∈ I` for all `a, b ∈ I` and `r ∈ R`. -/
theorem lem2_2_nonempty_iff_hyperideal (I : Set R) (hne : I.Nonempty) :
    (∀ a ∈ I, ∀ b ∈ I, HyperAdd.hadd a (-b) ⊆ I) ∧ (∀ r : R, ∀ a ∈ I, r * a ∈ I) ↔
      ∃ J : Hyperideal R, (J : Set R) = I := by
  refine ⟨fun ⟨hsub, hmul⟩ ↦ ?_, fun ⟨J, hJ⟩ ↦ ?_⟩
  · obtain ⟨x₀, hx₀⟩ := hne
    have h0 : (0 : R) ∈ I := hsub x₀ hx₀ x₀ hx₀ (Polygroup.zero_mem_hadd_neg x₀)
    have hneg : ∀ a ∈ I, -a ∈ I := fun a ha ↦ by
      have hmem : -a ∈ HyperAdd.hadd (0 : R) (-a) := by simp
      exact hsub 0 h0 a ha hmem
    have hadd : ∀ {a b : R}, a ∈ I → b ∈ I → HyperAdd.hadd a b ⊆ I := by
      intro a b ha hb
      have hnb : -b ∈ I := hneg b hb
      have hsub' := hsub a ha (-b) hnb
      rwa [neg_neg] at hsub'
    refine ⟨{ carrier := I
              zero_mem' := h0
              hadd_subset' := hadd
              neg_mem' := fun ha ↦ hneg _ ha
              mul_left_mem' := fun r ha ↦ hmul r ha
              mul_right_mem' := fun {a} r ha ↦ mul_comm a r ▸ hmul r a ha }, rfl⟩
  · subst hJ
    refine ⟨fun a ha b hb c hc ↦ J.hadd_subset ha (J.neg_mem hb) hc,
      fun r a ha ↦ J.mul_left_mem r ha⟩

/-- Definition `\ref{ii-3}`: A good homomorphism `f : R → S` between unital commutative Krasner
hyperrings (`UnitalKrasnerHom R S`) preserves hyperaddition `f (a + b) = f a + f b`,
multiplication `f (a * b) = f a * f b`, `0`, and `1`. -/
theorem def2_3_goodHomomorphism_laws {S : Type v} [CommKrasnerHyperring S]
    (f : UnitalKrasnerHom R S) (a b : R) :
    (f '' HyperAdd.hadd a b = HyperAdd.hadd (f a) (f b)) ∧
      f (a * b) = f a * f b ∧ f 0 = 0 ∧ f 1 = 1 :=
  ⟨f.image_hadd a b, f.map_mul a b, f.map_zero, f.map_one⟩

/-- Krull's existence theorem for maximal hyperideals (Section 2, line 246): every proper
hyperideal `I` of `R` is contained in a maximal hyperideal `M`. -/
theorem exists_le_isMaximal_of_ne_top {I : Hyperideal R} (hI : I ≠ ⊤) :
    ∃ M : Hyperideal R, M.IsMaximal ∧ I ≤ M :=
  Hyperideal.exists_le_isMaximal hI

/-- Every maximal hyperideal of `R` is prime, and prime hyperideals are characterized
elementwise by `a * b ∈ P → a ∈ P ∨ b ∈ P` (Section 2, line 246). -/
theorem isMaximal_isPrime_and_elem_iff (P M : Hyperideal R) :
    (M.IsMaximal → M.IsPrime) ∧
      (P.IsPrime ↔ P ≠ ⊤ ∧ ∀ a b : R, a * b ∈ P → a ∈ P ∨ b ∈ P) :=
  ⟨Hyperideal.IsMaximal.isPrime, Hyperideal.isPrime_iff_mem_mul⟩

/-- Proposition `\ref{ii-6}`(i): For a proper hyperideal `I` of `R`, `I` is prime if and only
if the quotient hyperring `R ⧸ I` is an integral Krasner hyperdomain (`IsKrasnerDomain`). -/
theorem prop2_6_prime_iff_domain (I : Hyperideal R) (hI : I ≠ ⊤) :
    I.IsPrime ↔ IsKrasnerDomain (R ⧸ I) := by
  rw [Hyperideal.isPrime_iff_mem_mul]
  refine ⟨fun ⟨_, hprime⟩ ↦ ?_, fun hdom ↦ ⟨hI, fun a b hab ↦ ?_⟩⟩
  · have hnt : Nontrivial (R ⧸ I) := ⟨⟨1, 0, fun h10 ↦ hI (Hyperideal.eq_top_iff_one_mem.mpr
        (Hyperideal.mkQ_eq_zero_iff.mp h10))⟩⟩
    have hnzd : NoZeroDivisors (R ⧸ I) := ⟨fun {q₁ q₂} hmul ↦ by
      refine _root_.Quotient.inductionOn₂ q₁ q₂ (fun a b hmul ↦ ?_) hmul
      change Hyperideal.mkQ I (a * b) = 0 at hmul
      rw [Hyperideal.mkQ_eq_zero_iff] at hmul
      exact (hprime a b hmul).imp
        (fun ha ↦ Hyperideal.mkQ_eq_zero_iff.mpr ha)
        (fun hb ↦ Hyperideal.mkQ_eq_zero_iff.mpr hb)⟩
    exact { toNontrivial := hnt, toNoZeroDivisors := hnzd }
  · have hmul : Hyperideal.mkQ I (a * b) = 0 := Hyperideal.mkQ_eq_zero_iff.mpr hab
    have hmul' : Hyperideal.mkQ I a * Hyperideal.mkQ I b = 0 := hmul
    rcases hdom.eq_zero_or_eq_zero_of_mul_eq_zero hmul' with ha | hb
    · exact Or.inl (Hyperideal.mkQ_eq_zero_iff.mp ha)
    · exact Or.inr (Hyperideal.mkQ_eq_zero_iff.mp hb)

/-- Proposition `\ref{ii-6}`(ii): A hyperideal `I` of `R` is maximal if and only if the quotient
hyperring `R ⧸ I` extends to a Krasner hyperfield (`KrasnerHyperfield`). -/
theorem prop2_6_maximal_iff_hyperfield (I : Hyperideal R) :
    I.IsMaximal ↔
      ∃ hf : KrasnerHyperfield (R ⧸ I),
        hf.toCommKrasnerHyperring = Hyperideal.instCommKrasnerHyperringQuotient I := by
  classical
  refine ⟨fun hM ↦ ?_, fun ⟨hf, hinst⟩ ↦ ?_⟩
  · have hne : Nontrivial (R ⧸ I) := ⟨⟨1, 0, fun h10 ↦ hM.1 (Hyperideal.eq_top_iff_one_mem.mpr
        (Hyperideal.mkQ_eq_zero_iff.mp h10))⟩⟩
    have hex : ∀ q : R ⧸ I, q ≠ 0 → ∃ u : R ⧸ I, q * u = 1 := by
      intro q hq
      obtain ⟨r, rfl⟩ := Hyperideal.mkQ_surjective I q
      have hrI : r ∉ I := fun hr ↦ hq (Hyperideal.mkQ_eq_zero_iff.mpr hr)
      have hsup : I ⊔ Hyperideal.span ({r} : Set R) = ⊤ := by
        refine hM.2 _ (lt_of_le_of_ne le_sup_left fun heq ↦ hrI ?_)
        rw [heq]
        exact (le_sup_right : Hyperideal.span ({r} : Set R) ≤ I ⊔ Hyperideal.span {r})
          (Hyperideal.subset_span (Set.mem_singleton r))
      have h1 : (1 : R) ∈ I ⊔ Hyperideal.span ({r} : Set R) := by rw [hsup]; trivial
      rcases Hyperideal.mem_sup_iff.mp h1 with ⟨a, haI, b, hbspan, h1ab⟩
      rcases Hyperideal.mem_span_singleton.mp hbspan with ⟨s, rfl⟩
      refine ⟨Hyperideal.mkQ I s, ?_⟩
      change Hyperideal.mkQ I (r * s) = Hyperideal.mkQ I 1
      rw [Hyperideal.mkQ_eq_iff]
      refine Set.mem_iUnion₂.mpr ⟨-a, I.neg_mem haI, ?_⟩
      rw [mul_comm]
      exact (Polygroup.mem_hadd_rev h1ab).2
    let invFn : R ⧸ I → R ⧸ I := fun q ↦ if hq : q ≠ 0 then Classical.choose (hex q hq) else 0
    let _ : Inv (R ⧸ I) := ⟨invFn⟩
    refine ⟨{ toCommKrasnerHyperring := inferInstance
              exists_pair_ne := Nontrivial.exists_pair_ne
              inv_zero := by
                change invFn 0 = 0
                simp [invFn]
              mul_inv_cancel := fun q hq ↦ by
                change q * invFn q = 1
                dsimp only [invFn]
                rw [dite_eq_left_of_eq_true (eq_true hq)]
                exact Classical.choose_spec (hex q hq) }, rfl⟩
  · cases hf
    dsimp only at hinst
    subst hinst
    refine ⟨fun htop ↦ ?_, fun J hIJ ↦ ?_⟩
    · have h01 : (1 : R ⧸ I) = 0 := by
        have h1I : (1 : R) ∈ I := by rw [htop]; trivial
        exact Hyperideal.mkQ_eq_zero_iff.mpr h1I
      exact one_ne_zero h01
    · obtain ⟨r, hrJ, hrI⟩ := IsConcreteLE.exists_of_lt hIJ
      have hq : Hyperideal.mkQ I r ≠ 0 := fun h0 ↦ hrI (Hyperideal.mkQ_eq_zero_iff.mp h0)
      have hu : Hyperideal.mkQ I r * (Hyperideal.mkQ I r)⁻¹ = 1 :=
        ‹∀ (a : R ⧸ I), a ≠ 0 → a * a⁻¹ = 1› (Hyperideal.mkQ I r) hq
      obtain ⟨s, hs⟩ := Hyperideal.mkQ_surjective I (Hyperideal.mkQ I r)⁻¹
      rw [← hs] at hu
      have hu' : Hyperideal.mkQ I (r * s) = Hyperideal.mkQ I 1 := hu
      rw [Hyperideal.mkQ_eq_iff] at hu'
      rcases Set.mem_iUnion₂.mp hu' with ⟨a, haI, h1ars⟩
      have h1 : (1 : R) ∈ J :=
        J.hadd_subset (J.neg_mem (hIJ.le haI)) (J.mul_right_mem s hrJ)
          (Polygroup.mem_hadd_rev h1ars).2
      exact Hyperideal.eq_top_iff_one_mem.mpr h1

/-- Equation (3) (Section 2, lines 260–264): Complete lattice isomorphism
`StronglyRegularRel R ≃o {I : Hyperideal R // I.IsNormal}` sending `ρ ↦ ρ(0)`. -/
def stronglyRegularRel_orderIso_normalHyperideal :
    StronglyRegularRel R ≃o {I : Hyperideal R // I.IsNormal} :=
  StronglyRegularRel.orderIsoNormalHyperideal

end HyperringFoundations

section TopologicalPreliminaries

/-- Definition `\ref{ii-12}`: Characterization of disconnected spaces, irreducible spaces,
`T₀`-spaces, `T₁`-spaces, and `T₂` (Hausdorff) spaces via open and closed sets. -/
theorem def2_12_topological_notions (T : Type u) [TopologicalSpace T] :
    ((¬ ConnectedSpace T ∧ Nonempty T) ↔
      ∃ U V : Set T, IsClosed U ∧ IsClosed V ∧ U.Nonempty ∧ V.Nonempty ∧
        Disjoint U V ∧ U ∪ V = Set.univ) ∧
    (IrreducibleSpace T ↔
      Nonempty T ∧ ∀ U V : Set T, IsOpen U → IsOpen V → U.Nonempty → V.Nonempty →
        (U ∩ V).Nonempty) ∧
    (T0Space T ↔ ∀ a b : T, a ≠ b →
      (∃ U : Set T, IsOpen U ∧ a ∈ U ∧ b ∉ U) ∨ (∃ V : Set T, IsOpen V ∧ b ∈ V ∧ a ∉ V)) ∧
    (T1Space T ↔ ∀ a b : T, a ≠ b →
      (∃ U : Set T, IsOpen U ∧ a ∈ U ∧ b ∉ U) ∧ (∃ V : Set T, IsOpen V ∧ b ∈ V ∧ a ∉ V)) ∧
    (T2Space T ↔ ∀ a b : T, a ≠ b →
      ∃ U V : Set T, IsOpen U ∧ IsOpen V ∧ a ∈ U ∧ b ∈ V ∧ Disjoint U V) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun ⟨hnc, hne⟩ ↦ ?_, fun ⟨U, V, hUc, hVc, hUne, hVne, hdisj, huniv⟩ ↦ ?_⟩
    · rw [connectedSpace_iff_clopen] at hnc
      push Not at hnc
      obtain ⟨U, hUclopen, hUne, hUnuniv⟩ := hnc hne
      refine ⟨U, Uᶜ, hUclopen.isClosed, hUclopen.isOpen.isClosed_compl, hUne,
        Set.nonempty_compl.mpr hUnuniv, disjoint_compl_right, Set.union_compl_self U⟩
    · refine ⟨fun hconn ↦ ?_, ⟨hUne.some⟩⟩
      have hcomp : Uᶜ = V := by
        ext x
        refine ⟨fun hnx ↦ (Set.eq_univ_iff_forall.mp huniv x).resolve_left hnx,
          fun hxV hxU ↦ Set.disjoint_left.mp hdisj hxU hxV⟩
      have hUopen : IsOpen U := isClosed_compl_iff.mp (hcomp ▸ hVc)
      rcases (connectedSpace_iff_clopen.mp hconn).2 U ⟨hUc, hUopen⟩ with hemp | huniv'
      · exact hUne.ne_empty hemp
      · exact hVne.ne_empty (Set.eq_empty_of_forall_notMem fun x hxV ↦
          Set.disjoint_left.mp hdisj (huniv' ▸ trivial) hxV)
  · refine ⟨fun hirr ↦ ⟨hirr.toNonempty, fun U V hU hV hUne hVne ↦ ?_⟩,
      fun ⟨hne, hpre⟩ ↦ IrreducibleSpace.mk
        (toPreirreducibleSpace := ⟨fun U V hU hV hUne hVne ↦ by
          simpa using hpre U V hU hV (by simpa using hUne) (by simpa using hVne)⟩)
        (toNonempty := hne)⟩
    have h := hirr.isPreirreducible_univ U V hU hV
      (by simpa using hUne) (by simpa using hVne)
    simpa using h
  · refine ⟨fun ht0 a b hab ↦ ?_, fun h ↦ ⟨fun {a b} hinsep ↦ ?_⟩⟩
    · by_contra hnot
      push Not at hnot
      refine hab (ht0.t0 (inseparable_iff_forall_isOpen.mpr fun U hU ↦ ?_))
      exact ⟨fun haU ↦ hnot.1 U hU haU, fun hbU ↦ hnot.2 U hU hbU⟩
    · by_contra hab
      rcases h a b hab with ⟨U, hU, haU, hbU⟩ | ⟨V, hV, hbV, haV⟩
      · exact hbU ((inseparable_iff_forall_isOpen.mp hinsep U hU).mp haU)
      · exact haV ((inseparable_iff_forall_isOpen.mp hinsep V hV).mpr hbV)
  · refine ⟨fun ht1 a b hab ↦ ⟨⟨{b}ᶜ, isOpen_compl_iff.mpr (ht1.t1 b), hab, fun h ↦ h rfl⟩,
        ⟨{a}ᶜ, isOpen_compl_iff.mpr (ht1.t1 a), hab.symm, fun h ↦ h rfl⟩⟩,
      fun h ↦ ⟨fun x ↦ isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun y hy ↦ ?_)⟩⟩
    obtain ⟨U, hU, hyU, hxU⟩ := (h y x hy).1
    exact Filter.mem_of_superset (hU.mem_nhds hyU) fun z hzU hzx ↦ hxU (hzx ▸ hzU)
  · exact ⟨fun ht2 a b hab ↦ ht2.t2 hab, fun h ↦ ⟨fun {a b} hab ↦ h a b hab⟩⟩

/-- Theorem `\ref{ii-13}`(i): If `S` is an irreducible subspace of `T`, then its closure
`closure S` is irreducible. -/
theorem thm2_13_irreducible_closure {T : Type u} [TopologicalSpace T] {S : Set T}
    (hS : IsIrreducible S) : IsIrreducible (closure S) :=
  hS.closure

/-- Theorem `\ref{ii-13}`(ii): Every irreducible subspace `S` of `T` is contained in a maximal
irreducible subspace (an irreducible component of `T`). -/
theorem thm2_13_exists_le_irreducibleComponent {T : Type u} [TopologicalSpace T] {S : Set T}
    (hS : IsIrreducible S) :
    ∃ C ∈ irreducibleComponents T, S ⊆ C := by
  obtain ⟨C, hSC, hmax⟩ := zorn_subset_nonempty {K : Set T | IsIrreducible K}
    (fun c hc hchain ⟨s₀, hs₀⟩ ↦ ⟨⋃₀ c, ⟨⟨(hc hs₀).1.some, Set.mem_sUnion.mpr ⟨s₀, hs₀,
        (hc hs₀).1.some_mem⟩⟩,
      fun U V hU hV ⟨x, ⟨s₁, hs₁, hxs₁⟩, hxU⟩ ⟨y, ⟨s₂, hs₂, hys₂⟩, hyV⟩ ↦ by
        rcases hchain.total hs₁ hs₂ with h12 | h21
        · obtain ⟨z, hzs₂, hzUV⟩ := (hc hs₂).2 U V hU hV ⟨x, h12 hxs₁, hxU⟩ ⟨y, hys₂, hyV⟩
          exact ⟨z, Set.mem_sUnion.mpr ⟨s₂, hs₂, hzs₂⟩, hzUV⟩
        · obtain ⟨z, hzs₁, hzUV⟩ := (hc hs₁).2 U V hU hV ⟨x, hxs₁, hxU⟩ ⟨y, h21 hys₂, hyV⟩
          exact ⟨z, Set.mem_sUnion.mpr ⟨s₁, hs₁, hzs₁⟩, hzUV⟩⟩,
      fun s hs ↦ Set.subset_sUnion_of_mem hs⟩) S hS
  exact ⟨C, hmax, hSC⟩

/-- Theorem `\ref{ii-13}`(iii): The irreducible components of `T` are closed and cover `T`. -/
theorem thm2_13_irreducibleComponents_closed_cover {T : Type u} [TopologicalSpace T] :
    (∀ C ∈ irreducibleComponents T, IsClosed C) ∧
      ⋃₀ irreducibleComponents T = Set.univ :=
  ⟨fun _ hC ↦ isClosed_of_mem_irreducibleComponents _ hC, sUnion_irreducibleComponents⟩

end TopologicalPreliminaries

end Papers.arxiv_2502_15748
