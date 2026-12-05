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

public import Papers.arxiv_2502_15748.FundamentalRelations

/-!
# Section 4 (Part 2) & Section 5: Functoriality of `Spec(-)` and `γ*`, and Prime Relations `V_R`

This module formalizes Theorem `\ref{iv-3}` through Theorem `\ref{iv-8}` of Section 4 and the
topology and functoriality results of Section 5 (`\section{Conclusions}`) of Reza Ameri and
Behnam Afshar, *Zariski topology of (Krasner) hyperrings* (`arXiv:2502.15748v1`):
- Prime spectrum of the fundamental ring `R / γ*`: homeomorphism
  `Spec(DiscreteHyper (R / γ*)) ≃ₜ V(γ*(0))` and `PrimeSpectrum (R / γ*) ≃ₜ V(γ*(0))`
  (Theorem `\ref{iv-3}`),
- Zariski closure of any subset `S ⊆ Spec(R)`: `closure S = V(⋂_{P ∈ S} P)` (Lemma `\ref{iv-4}`),
- Functorial properties (i)–(vi) of `f* = comap f : Spec(S) → Spec(R)` (Theorem `\ref{iv-5}`),
- Functoriality of `F : R ↦ R / γ*` and naturality square over `V(γ*(0))` (Theorem `\ref{iv-6}`),
- Contravariant functoriality of `Spec(-)` and commutativity of `Spec ∘ γ*` with `F ∘ Spec`
  (Theorems `\ref{iv-7}` and `\ref{iv-8}`),
- Topology on the space `V_R` of prime strongly regular relations, homeomorphism `V_R ≃ₜ V(γ*(0))`,
  and functoriality of prime strongly regular selections into integral domains (Section 5).
-/

@[expose] public section

namespace Papers.arxiv_2502_15748

open Topology

universe u v w

section FundamentalRingSpectrumAndFunctoriality

/-- Canonical unital good Krasner homomorphism `R → DiscreteHyper (FundamentalRing R)`. -/
def fundamentalRingUnitalHom (R : Type u) [CommKrasnerHyperring R] :
    UnitalKrasnerHom R (DiscreteHyper (FundamentalRing R)) :=
  ⟨FundamentalRing.mkHom, FundamentalRing.mkHom_one⟩

@[simp] theorem fundamentalRingUnitalHom_apply {R : Type u} [CommKrasnerHyperring R] (x : R) :
    fundamentalRingUnitalHom R x = ⟨FundamentalRing.mk x⟩ := rfl

theorem fundamentalRingUnitalHom_surjective (R : Type u) [CommKrasnerHyperring R] :
    Function.Surjective (fundamentalRingUnitalHom R) := by
  rintro ⟨q⟩
  refine FundamentalRing.ind (fun x ↦ ⟨x, rfl⟩) q

/-- A good isomorphism `A ≃+* B` (i.e. `KrasnerEquiv A B`) of commutative Krasner hyperrings
induces a homeomorphism `Spec B ≃ₜ Spec A`. -/
noncomputable def specHomeomorphOfKrasnerEquiv {A : Type u} {B : Type v}
    [CommKrasnerHyperring A] [CommKrasnerHyperring B] (e : KrasnerEquiv A B) :
    Spec B ≃ₜ Spec A where
  toFun := KrasnerSpectrum.comap e.toUnitalKrasnerHom
  invFun := KrasnerSpectrum.comap e.symm.toUnitalKrasnerHom
  left_inv P := by
    apply KrasnerSpectrum.ext
    ext x
    simp
  right_inv P := by
    apply KrasnerSpectrum.ext
    ext x
    simp
  continuous_toFun := (KrasnerSpectrum.comap e.toUnitalKrasnerHom).continuous
  continuous_invFun := (KrasnerSpectrum.comap e.symm.toUnitalKrasnerHom).continuous

/-- Theorem `\ref{iv-3}`: For every commutative Krasner hyperring `R`, the canonical projection
`R → DiscreteHyper (FundamentalRing R)` induces a closed topological embedding onto `V(γ*(0))`,
yielding canonical homeomorphisms `Spec(DiscreteHyper (R / γ*)) ≃ₜ V(γ*(0))` and
`PrimeSpectrum (R / γ*) ≃ₜ V(γ*(0))`. -/
noncomputable def thm4_3_fundamentalRing_spectrum_homeomorph
    (R : Type u) [CommKrasnerHyperring R] :
    Spec (DiscreteHyper (FundamentalRing R)) ≃ₜ def3_3_V (gammaStarZero R : Set R) := by
  let he : KrasnerEquiv
      (R ⧸ Hyperideal.ker (fundamentalRingUnitalHom R).toKrasnerHom)
      (DiscreteHyper (FundamentalRing R)) :=
    Hyperideal.quotientKerEquivOfSurjective
      (fundamentalRingUnitalHom R).toKrasnerHom
      (fundamentalRingUnitalHom_surjective R)
  have hker : Hyperideal.ker (fundamentalRingUnitalHom R).toKrasnerHom = gammaStarZero R := by
    refine SetLike.ext fun x ↦ ?_
    rw [Hyperideal.mem_ker, gammaStarZero, StronglyRegularRel.mem_zeroHyperideal]
    exact DiscreteHyper.ext_iff.trans
      (StronglyRegularRel.mk_eq_mk_iff.trans
        ⟨fun h ↦ (gammaStar R).symm h, fun h ↦ (gammaStar R).symm h⟩)
  have hcomp : he.toUnitalKrasnerHom.comp
      (Hyperideal.mkUnitalQ (Hyperideal.ker (fundamentalRingUnitalHom R).toKrasnerHom)) =
      fundamentalRingUnitalHom R := by
    ext x; rfl
  have hemb : Topology.IsClosedEmbedding
      (KrasnerSpectrum.comap (fundamentalRingUnitalHom R)) := by
    rw [← hcomp, KrasnerSpectrum.comap_comp]
    exact (KrasnerSpectrum.isClosedEmbedding_comap_mkUnitalQ _).comp
      (specHomeomorphOfKrasnerEquiv he).isClosedEmbedding
  have hsurj_he : Set.range (KrasnerSpectrum.comap he.toUnitalKrasnerHom) = Set.univ :=
    (specHomeomorphOfKrasnerEquiv he).surjective.range_eq
  have hrange : Set.range (KrasnerSpectrum.comap (fundamentalRingUnitalHom R)) =
      def3_3_V (gammaStarZero R : Set R) := by
    rw [← hcomp, KrasnerSpectrum.comap_comp, ContinuousMap.coe_comp,
      Set.range_comp, hsurj_he, Set.image_univ,
      KrasnerSpectrum.range_comap_mkUnitalQ, hker]
    rfl
  exact hemb.toIsEmbedding.toHomeomorph.trans (Homeomorph.setCongr hrange)

theorem thm4_3_range_comap_fundamentalRing (R : Type u) [CommKrasnerHyperring R] :
    Set.range (KrasnerSpectrum.comap (fundamentalRingUnitalHom R)) =
      def3_3_V (gammaStarZero R : Set R) := by
  ext P
  refine ⟨?_, fun hP ↦ ?_⟩
  · rintro ⟨y, rfl⟩ x hx
    change (⟨FundamentalRing.mk x⟩ : DiscreteHyper (FundamentalRing R)) ∈ y.asHyperideal
    have hx0 : FundamentalRing.mk x = 0 :=
      StronglyRegularRel.mk_eq_mk_iff.mpr
        ((gammaStar R).symm (StronglyRegularRel.mem_zeroHyperideal.mp hx))
    rw [hx0]
    exact y.asHyperideal.zero_mem
  · obtain ⟨y, hy⟩ := (thm4_3_fundamentalRing_spectrum_homeomorph R).surjective ⟨P, hP⟩
    exact ⟨y, congrArg Subtype.val hy⟩

/-- Lemma `\ref{iv-4}`: For every subset `S ⊆ Spec(R)`, the Zariski closure `closure S` is
equal to `V(⨅ P ∈ S, P)`. -/
theorem lem4_4_closure_eq_zeroLocus_iInf {R : Type u} [CommKrasnerHyperring R]
    (S : Set (Spec R)) :
    closure S = def3_3_V ((⨅ P ∈ S, P.asHyperideal : Hyperideal R) : Set R) := by
  refine le_antisymm ?_ ?_
  · refine (KrasnerSpectrum.isClosed_zeroLocus _).closure_subset_iff.mpr fun P hPS ↦ ?_
    exact (iInf₂_le P hPS : (⨅ Q ∈ S, Q.asHyperideal) ≤ P.asHyperideal)
  · rcases (KrasnerSpectrum.isClosed_iff_zeroLocus_hyperideal (closure S)).mp isClosed_closure
      with ⟨I, hI⟩
    rw [hI]
    refine KrasnerSpectrum.zeroLocus_anti
      (SetLike.coe_subset_coe.mpr
        (le_iInf fun (P : Spec R) ↦ le_iInf fun (hPS : P ∈ S) ↦ ?_))
    have hP_mem : P ∈ KrasnerSpectrum.zeroLocus (I : Set R) := hI ▸ subset_closure hPS
    exact SetLike.coe_subset_coe.mp hP_mem

/-- Theorem `\ref{iv-5}`: Let `f : R → S` be a unital good homomorphism of commutative Krasner
hyperrings and `f* = comap f : Spec(S) → Spec(R)`. Then:
(i) `(f*)⁻¹(V(I)) = V(I^e)` for every hyperideal `I` of `R`;
(ii) `(f*)⁻¹(W(x)) = W(f(x))` for every `x ∈ R`;
(iii) `closure (f*(V(J))) = V(J^c)` for every hyperideal `J` of `S`;
(iv) if `f` is surjective, `f*` is a closed topological embedding onto `V(ker f)`;
(v) `f*(Spec(S))` is dense in `Spec(R)` iff `ker f ≤ √(0)` (in particular when `f` is injective);
(vi) `(g ∘ f)* = f* ∘ g*`. -/
theorem thm4_5_comap_properties {R : Type u} {S : Type v} {T : Type w}
    [CommKrasnerHyperring R] [CommKrasnerHyperring S] [CommKrasnerHyperring T]
    (f : UnitalKrasnerHom R S) (g : UnitalKrasnerHom S T) :
    (∀ I : Hyperideal R,
        KrasnerSpectrum.comap f ⁻¹' def3_3_V (I : Set R) =
          def3_3_V (Hyperideal.map f.toKrasnerHom I : Set S)) ∧
      (∀ x : R,
        KrasnerSpectrum.comap f ⁻¹' def3_17_W x = def3_17_W (f x)) ∧
      (∀ J : Hyperideal S,
        closure (KrasnerSpectrum.comap f '' def3_3_V (J : Set S)) =
          def3_3_V (Hyperideal.comap f.toKrasnerHom J : Set R)) ∧
      (Function.Surjective f →
        Topology.IsClosedEmbedding (KrasnerSpectrum.comap f) ∧
          Set.range (KrasnerSpectrum.comap f) =
            def3_3_V (Hyperideal.ker f.toKrasnerHom : Set R)) ∧
      ((DenseRange (KrasnerSpectrum.comap f) ↔
          Hyperideal.ker f.toKrasnerHom ≤ Hyperideal.nilradical R) ∧
        (Function.Injective f → DenseRange (KrasnerSpectrum.comap f))) ∧
      (KrasnerSpectrum.comap (g.comp f) =
        (KrasnerSpectrum.comap f).comp (KrasnerSpectrum.comap g)) := by
  refine ⟨fun I ↦ KrasnerSpectrum.preimage_zeroLocus_hyperideal f I,
    fun x ↦ KrasnerSpectrum.preimage_basicOpen f x,
    fun J ↦ ?_, fun hsurj ↦ ?_, ⟨KrasnerSpectrum.denseRange_comap_iff f, fun hinj ↦ ?_⟩,
    KrasnerSpectrum.comap_comp g f⟩
  · rw [lem4_4_closure_eq_zeroLocus_iInf]
    have hinf_eq : (⨅ P ∈ KrasnerSpectrum.comap f '' def3_3_V (J : Set S), P.asHyperideal) =
        (Hyperideal.comap f.toKrasnerHom J).radical := by
      refine le_antisymm ?_ ?_
      · intro r hr
        have hfr_rad : f r ∈ J.radical := by
          rw [Hyperideal.radical_eq_sInf J, ← SetLike.mem_coe, Hyperideal.coe_sInf,
            Set.mem_iInter₂]
          intro Q hQ_mem
          rcases hQ_mem with ⟨hQ, hJQ⟩
          have hmem : KrasnerSpectrum.comap f ⟨Q, hQ⟩ ∈
              KrasnerSpectrum.comap f '' def3_3_V (J : Set S) :=
            ⟨⟨Q, hQ⟩, hJQ, rfl⟩
          exact (iInf₂_le (KrasnerSpectrum.comap f ⟨Q, hQ⟩) hmem :
            (⨅ P ∈ KrasnerSpectrum.comap f '' def3_3_V (J : Set S), P.asHyperideal) ≤
              Hyperideal.comap f.toKrasnerHom Q) hr
        rcases Hyperideal.mem_radical_iff.mp hfr_rad with ⟨n, hn⟩
        refine Hyperideal.mem_radical_iff.mpr ⟨n, ?_⟩
        change f (r ^ n) ∈ J
        have hpow : ∀ k : ℕ, f (r ^ k) = f r ^ k := by
          intro k
          induction k with
          | zero => simp
          | succ d ih => rw [pow_succ, pow_succ, f.map_mul, ih]
        rw [hpow]
        exact hn
      · rw [Hyperideal.radical_eq_sInf]
        refine le_iInf₂ fun P hP ↦ ?_
        rcases hP with ⟨Q, hQJ, rfl⟩
        refine sInf_le ⟨KrasnerSpectrum.comap_isPrime f Q.isPrime, ?_⟩
        intro r hrJ
        exact hQJ hrJ
    rw [hinf_eq]
    exact KrasnerSpectrum.zeroLocus_radical (Hyperideal.comap f.toKrasnerHom J)
  · let e : KrasnerEquiv (R ⧸ Hyperideal.ker f.toKrasnerHom) S :=
      Hyperideal.quotientKerEquivOfSurjective f.toKrasnerHom hsurj
    have hcomp : e.toUnitalKrasnerHom.comp
        (Hyperideal.mkUnitalQ (Hyperideal.ker f.toKrasnerHom)) = f := by
      ext x; rfl
    have hemb : Topology.IsClosedEmbedding (KrasnerSpectrum.comap f) := by
      rw [← hcomp, KrasnerSpectrum.comap_comp]
      exact (KrasnerSpectrum.isClosedEmbedding_comap_mkUnitalQ
          (Hyperideal.ker f.toKrasnerHom)).comp
        (specHomeomorphOfKrasnerEquiv e).isClosedEmbedding
    have hsurj_e : Set.range (KrasnerSpectrum.comap e.toUnitalKrasnerHom) = Set.univ :=
      (specHomeomorphOfKrasnerEquiv e).surjective.range_eq
    refine ⟨hemb, ?_⟩
    rw [← hcomp, KrasnerSpectrum.comap_comp, ContinuousMap.coe_comp,
      Set.range_comp, hsurj_e, Set.image_univ]
    exact KrasnerSpectrum.range_comap_mkUnitalQ (Hyperideal.ker f.toKrasnerHom)
  · refine (KrasnerSpectrum.denseRange_comap_iff f).mpr fun x hx ↦ ?_
    have hx0 : x = 0 := hinj (hx.trans f.map_zero.symm)
    rw [hx0]
    exact (Hyperideal.nilradical R).zero_mem

/-- Theorem `\ref{iv-6}`: Functoriality of `F : R ↦ DiscreteHyper (FundamentalRing R)` and
naturality of the canonical projections `π_R : Spec(DiscreteHyper (R / γ*)) → V(γ*(0))`. -/
theorem thm4_6_fundamentalRing_functoriality_and_naturality
    {R : Type u} {S : Type v} {T : Type w}
    [CommKrasnerHyperring R] [CommKrasnerHyperring S] [CommKrasnerHyperring T]
    (f : UnitalKrasnerHom R S) (g : UnitalKrasnerHom S T) :
    let Ff : UnitalKrasnerHom (DiscreteHyper (FundamentalRing R))
        (DiscreteHyper (FundamentalRing S)) :=
      (FundamentalRing.map f.toKrasnerHom f.map_one).toUnitalKrasnerHom
    let Fg : UnitalKrasnerHom (DiscreteHyper (FundamentalRing S))
        (DiscreteHyper (FundamentalRing T)) :=
      (FundamentalRing.map g.toKrasnerHom g.map_one).toUnitalKrasnerHom
    let Fgf : UnitalKrasnerHom (DiscreteHyper (FundamentalRing R))
        (DiscreteHyper (FundamentalRing T)) :=
      (FundamentalRing.map (g.comp f).toKrasnerHom (g.comp f).map_one).toUnitalKrasnerHom
    (KrasnerSpectrum.comap
        ((FundamentalRing.map (UnitalKrasnerHom.id R).toKrasnerHom rfl).toUnitalKrasnerHom) =
      ContinuousMap.id _) ∧
      (KrasnerSpectrum.comap Fgf =
        (KrasnerSpectrum.comap Ff).comp (KrasnerSpectrum.comap Fg)) ∧
      (∀ y : Spec (DiscreteHyper (FundamentalRing S)),
        KrasnerSpectrum.comap f
            (KrasnerSpectrum.comap (fundamentalRingUnitalHom S) y) =
          KrasnerSpectrum.comap (fundamentalRingUnitalHom R)
            (KrasnerSpectrum.comap Ff y)) := by
  refine ⟨?_, ?_, ?_⟩
  · ext x r
    change (⟨FundamentalRing.map (KrasnerHom.id R) rfl r.val⟩ :
        DiscreteHyper (FundamentalRing R)) ∈ x.asHyperideal ↔ r ∈ x.asHyperideal
    rw [FundamentalRing.map_id]
    rfl
  · ext z r
    have hmap_comp :
        FundamentalRing.map (g.comp f).toKrasnerHom (g.comp f).map_one r.val =
          FundamentalRing.map g.toKrasnerHom g.map_one
            (FundamentalRing.map f.toKrasnerHom f.map_one r.val) :=
      DFunLike.congr_fun
        (FundamentalRing.map_comp g.toKrasnerHom g.map_one f.toKrasnerHom f.map_one) r.val
    change (⟨FundamentalRing.map (g.comp f).toKrasnerHom (g.comp f).map_one r.val⟩ :
        DiscreteHyper (FundamentalRing T)) ∈ z.asHyperideal ↔
      (⟨FundamentalRing.map g.toKrasnerHom g.map_one
        (FundamentalRing.map f.toKrasnerHom f.map_one r.val)⟩ :
        DiscreteHyper (FundamentalRing T)) ∈ z.asHyperideal
    rw [hmap_comp]
  · intro y
    ext r
    rfl

/-- Theorem `\ref{iv-7}`: `Spec(-)` is a contravariant functor from unital commutative Krasner
hyperrings to topological spaces. -/
theorem thm4_7_spec_contravariant_functor
    {R : Type u} {S : Type v} {T : Type w}
    [CommKrasnerHyperring R] [CommKrasnerHyperring S] [CommKrasnerHyperring T]
    (f : UnitalKrasnerHom R S) (g : UnitalKrasnerHom S T) :
    Continuous (KrasnerSpectrum.comap f) ∧
      KrasnerSpectrum.comap (UnitalKrasnerHom.id R) = ContinuousMap.id (Spec R) ∧
      KrasnerSpectrum.comap (g.comp f) =
        (KrasnerSpectrum.comap f).comp (KrasnerSpectrum.comap g) :=
  ⟨(KrasnerSpectrum.comap f).continuous, KrasnerSpectrum.comap_id, KrasnerSpectrum.comap_comp g f⟩

/-- Theorem `\ref{iv-8}`: The fundamental functor `γ* : H.Rg → Rg` commutes with `Spec(-)` up to
the canonical spectrum homeomorphism `DiscreteHyper.krasnerSpectrumOrderIso`. -/
theorem thm4_8_fundamental_spec_commutativity
    {R : Type u} {S : Type v} [CommKrasnerHyperring R] [CommKrasnerHyperring S]
    (f : UnitalKrasnerHom R S) (y : Spec (DiscreteHyper (FundamentalRing S))) :
    DiscreteHyper.krasnerSpectrumOrderIso (FundamentalRing R)
        (KrasnerSpectrum.comap
          ((FundamentalRing.map f.toKrasnerHom f.map_one).toUnitalKrasnerHom) y) =
      PrimeSpectrum.comap (FundamentalRing.map f.toKrasnerHom f.map_one)
        (DiscreteHyper.krasnerSpectrumOrderIso (FundamentalRing S) y) := by
  ext q
  rfl

end FundamentalRingSpectrumAndFunctoriality

section Section5PrimeStronglyRegularTopology
variable (R : Type u) [CommKrasnerHyperring R]

/-- Section 5 (`V_R`, line 1116): The space of all proper prime strongly regular relations on
`R`. -/
def PrimeStronglyRegularRel : Type u :=
  {ρ : StronglyRegularRel R // ρ ≠ ⊤ ∧ IsPrimeRel ρ}

instance : PartialOrder (PrimeStronglyRegularRel R) := Subtype.partialOrder _

/-- Section 5 (`V(ρ)`, line 1116): Closed locus of a strongly regular relation `ρ ∈ 𝒮ℛ(R)` inside
`V_R = PrimeStronglyRegularRel R`. -/
def relZeroLocus (ρ : StronglyRegularRel R) : Set (PrimeStronglyRegularRel R) :=
  {τ : PrimeStronglyRegularRel R | ρ ≤ τ.1}

/-- Section 5 (lines 1116–1119): Lattice identities `V_R = V(γ*)`, `V(ρ) ∩ V(σ) = V(ρ ⊔ σ)`,
and `V(ρ) ∪ V(σ) = V(ρ ⊓ σ)` for strongly regular relations `ρ, σ ∈ 𝒮ℛ(R)`. -/
theorem sec5_prime_stronglyRegularRel_lattice_identities (ρ σ : StronglyRegularRel R) :
    relZeroLocus R (gammaStar R) = Set.univ ∧
      relZeroLocus R ⊤ = ∅ ∧
      relZeroLocus R ρ ∩ relZeroLocus R σ = relZeroLocus R (ρ ⊔ σ) ∧
      relZeroLocus R ρ ∪ relZeroLocus R σ = relZeroLocus R (ρ ⊓ σ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext τ
    exact ⟨fun _ ↦ trivial, fun _ ↦ gammaStar_le τ.1⟩
  · ext τ
    exact ⟨fun htop ↦ τ.2.1 (top_unique htop), fun h ↦ False.elim h⟩
  · ext τ
    refine ⟨fun ⟨(h1 : ρ ≤ τ.1), (h2 : σ ≤ τ.1)⟩ ↦ (sup_le h1 h2 : ρ ⊔ σ ≤ τ.1),
      fun (hsup : ρ ⊔ σ ≤ τ.1) ↦ ⟨le_trans le_sup_left hsup, le_trans le_sup_right hsup⟩⟩
  · ext τ
    refine ⟨fun h ↦ h.elim (fun (h1 : ρ ≤ τ.1) ↦ le_trans inf_le_left h1)
      (fun (h2 : σ ≤ τ.1) ↦ le_trans inf_le_right h2), ?_⟩
    intro (hinf : ρ ⊓ σ ≤ τ.1)
    let iso := thm4_3_stronglyRegularRelOrderIso R
    have hzero_inf : ρ.zeroHyperideal ⊓ σ.zeroHyperideal ≤ τ.1.zeroHyperideal := by
      have hmap := iso.monotone hinf
      rw [iso.map_inf] at hmap
      exact hmap
    have hτ_prime : τ.1.zeroHyperideal.IsPrime :=
      ((prop4_6_prime_and_primitive_rel_iff τ.1).1 τ.2.1).mp τ.2.2
    rcases hτ_prime.2 (le_trans Hyperideal.mul_le_inf hzero_inf) with hρ0 | hσ0
    · left
      exact iso.le_iff_le.mp (show iso ρ ≤ iso τ.1 from hρ0)
    · right
      exact iso.le_iff_le.mp (show iso σ ≤ iso τ.1 from hσ0)

/-- Order isomorphism between `V_R = PrimeStronglyRegularRel R` and the closed subspace
`V(γ*(0))` of `Spec(R)` (Section 5, line 1120). -/
def sec5_prime_stronglyRegularRelOrderIsoZeroLocus :
    PrimeStronglyRegularRel R ≃o def3_3_V (gammaStarZero R : Set R) where
  toFun τ := ⟨⟨τ.1.zeroHyperideal,
      ((prop4_6_prime_and_primitive_rel_iff τ.1).1 τ.2.1).mp τ.2.2⟩,
    (thm4_3_stronglyRegularRelOrderIso R τ.1).2⟩
  invFun P :=
    let ρ := (thm4_3_stronglyRegularRelOrderIso R).symm ⟨P.1.asHyperideal, P.2⟩
    ⟨ρ, ⟨fun htop ↦ P.1.isPrime.1 (by
        have h0 : ρ.zeroHyperideal = P.1.asHyperideal :=
          congrArg Subtype.val ((thm4_3_stronglyRegularRelOrderIso R).apply_symm_apply
            ⟨P.1.asHyperideal, P.2⟩)
        rw [← h0, htop]
        ext x; simp),
      ((prop4_6_prime_and_primitive_rel_iff ρ).1 (fun htop ↦ P.1.isPrime.1 (by
        have h0 : ρ.zeroHyperideal = P.1.asHyperideal :=
          congrArg Subtype.val ((thm4_3_stronglyRegularRelOrderIso R).apply_symm_apply
            ⟨P.1.asHyperideal, P.2⟩)
        rw [← h0, htop]
        ext x; simp))).mpr (by
        have h0 : ρ.zeroHyperideal = P.1.asHyperideal :=
          congrArg Subtype.val ((thm4_3_stronglyRegularRelOrderIso R).apply_symm_apply
            ⟨P.1.asHyperideal, P.2⟩)
        rw [h0]
        exact P.1.isPrime)⟩⟩
  left_inv τ := Subtype.ext ((thm4_3_stronglyRegularRelOrderIso R).left_inv τ.1)
  right_inv P := Subtype.ext (KrasnerSpectrum.ext (congrArg Subtype.val
    ((thm4_3_stronglyRegularRelOrderIso R).apply_symm_apply ⟨P.1.asHyperideal, P.2⟩)))
  map_rel_iff' := (thm4_3_stronglyRegularRelOrderIso R).map_rel_iff

/-- Section 5 (line 1120): Under the Zariski topology induced from `V(γ*(0))` (whose closed sets
are precisely `{V(ρ) | ρ ∈ 𝒮ℛ(R)}`), `V_R = PrimeStronglyRegularRel R` is homeomorphic to
`V(γ*(0)) ⊆ Spec(R)`. -/
noncomputable def sec5_prime_stronglyRegularRel_homeomorph_zeroLocus :
    let _ : TopologicalSpace (PrimeStronglyRegularRel R) :=
      TopologicalSpace.induced (sec5_prime_stronglyRegularRelOrderIsoZeroLocus R)
        (inferInstance : TopologicalSpace (def3_3_V (gammaStarZero R : Set R)))
    PrimeStronglyRegularRel R ≃ₜ def3_3_V (gammaStarZero R : Set R) :=
  let _ : TopologicalSpace (PrimeStronglyRegularRel R) :=
    TopologicalSpace.induced (sec5_prime_stronglyRegularRelOrderIsoZeroLocus R)
      (inferInstance : TopologicalSpace (def3_3_V (gammaStarZero R : Set R)))
  let e := sec5_prime_stronglyRegularRelOrderIsoZeroLocus R
  let hemb : Topology.IsEmbedding e := ⟨⟨rfl⟩, e.injective⟩
  hemb.toHomeomorph.trans
    ((Homeomorph.setCongr (Set.range_eq_univ.mpr e.surjective)).trans (Homeomorph.Set.univ _))

/-- Section 5 (line 1121): For every prime strongly regular relation `θ_R ∈ V_R`, the quotient
ring `R / θ_R` is an integral domain (`IsDomain`), and any natural family `θ` induces ring
homomorphisms of integral domains and continuous contravariant maps on Zariski prime spectra. -/
theorem sec5_prime_rel_section_functoriality
    {S : Type v} [CommKrasnerHyperring S]
    (θR : PrimeStronglyRegularRel R) (θS : PrimeStronglyRegularRel S)
    (f : UnitalKrasnerHom R S)
    (hcompat : ∀ x y : R, θR.1 x y → θS.1 (f x) (f y)) :
    IsDomain (StronglyRegularRel.Quotient θR.1) ∧
      IsDomain (StronglyRegularRel.Quotient θS.1) ∧
      ∃ φ : StronglyRegularRel.Quotient θR.1 →+* StronglyRegularRel.Quotient θS.1,
        ∀ x : R, φ (StronglyRegularRel.mk θR.1 x) = StronglyRegularRel.mk θS.1 (f x) := by
  have hdomR : IsDomain (StronglyRegularRel.Quotient θR.1) :=
    ((prop4_6_prime_and_primitive_rel_iff θR.1).2.1).mpr
      (((prop4_6_prime_and_primitive_rel_iff θR.1).1 θR.2.1).mp θR.2.2)
  have hdomS : IsDomain (StronglyRegularRel.Quotient θS.1) :=
    ((prop4_6_prime_and_primitive_rel_iff θS.1).2.1).mpr
      (((prop4_6_prime_and_primitive_rel_iff θS.1).1 θS.2.1).mp θS.2.2)
  let φ : StronglyRegularRel.Quotient θR.1 →+* StronglyRegularRel.Quotient θS.1 :=
    { toFun := _root_.Quotient.lift (fun x : R ↦ StronglyRegularRel.mk θS.1 (f x))
        fun _ _ hxy ↦ StronglyRegularRel.mk_eq_mk_iff.mpr (hcompat _ _ hxy)
      map_one' := by
        change StronglyRegularRel.mk θS.1 (f 1) = StronglyRegularRel.mk θS.1 1
        rw [f.map_one]
      map_mul' := StronglyRegularRel.ind₂ fun x y ↦ by
        change StronglyRegularRel.mk θS.1 (f (x * y)) =
          StronglyRegularRel.mk θS.1 (f x) * StronglyRegularRel.mk θS.1 (f y)
        rw [f.map_mul, StronglyRegularRel.mk_mul]
      map_zero' := by
        change StronglyRegularRel.mk θS.1 (f 0) = StronglyRegularRel.mk θS.1 0
        rw [f.map_zero]
      map_add' := StronglyRegularRel.ind₂ fun x y ↦ by
        obtain ⟨z, hz⟩ := Polygroup.hadd_nonempty x y
        have hfz : f z ∈ HyperAdd.hadd (f x) (f y) := f.image_hadd x y ▸ ⟨z, hz, rfl⟩
        rw [StronglyRegularRel.mk_add_eq_mk_of_mem θR.1 hz]
        change StronglyRegularRel.mk θS.1 (f z) =
          StronglyRegularRel.mk θS.1 (f x) + StronglyRegularRel.mk θS.1 (f y)
        rw [StronglyRegularRel.mk_add_eq_mk_of_mem θS.1 hfz] }
  exact ⟨hdomR, hdomS, φ, fun _ ↦ rfl⟩

end Section5PrimeStronglyRegularTopology

end Papers.arxiv_2502_15748
