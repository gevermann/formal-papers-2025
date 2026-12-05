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

public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Papers.arxiv_2510_14568.CompLaurent
public import Papers.arxiv_2510_14568.Decomposition

import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.Tactic.Linarith

/-!
# Computable Decidability of Expansivity for Group Cellular Automata

Formalizes the computable decision procedures and decidability theorems from
*Decidability and Characterization of Expansivity for Group Cellular Automata* (`arXiv:2510.14568`):
- **Theorem 5 decidability (`simpleiso`, `main.tex:1070`)**: computable injectivity, expansivity,
  and topological transitivity decision procedures on products of finite non-abelian simple groups.
- **Corollary 1 (`main.tex:926`)**: computable decidability of expansivity for GCAs on finite
  abelian groups.
- **Theorem 7 (`main2`, `main.tex:1156`)**: computable decidability of injectivity and expansivity
  for GCAs on arbitrary finite groups (with zero `noncomputable` / `Classical.choice` in the
  decision algorithms).
- Concrete non-degenerate joint-hypothesis witnesses on `(ℤ/2ℤ)^2`, `A_5^2`, and `S_3`.

## Main definitions

- `decideInjectiveNonAbelianIS`, `decideExpansiveNonAbelianIS`: computable decision procedures on
  any finite non-abelian invariantly simple group via minimal normal subgroups and cycle shift sums.
- `decideInjective`, `decideExpansive` (**Theorem 7**, `main2`, `main.tex:1156`): computable
  decision procedures for injectivity and expansivity of any local GCA on any finite group `G`.
- `decideExpansiveAbelian` (**Corollary 1**, `main.tex:926`): computable expansivity decision
  procedure for finite abelian groups.
- `decideExpansiveSimpleProd`, `decidableIsExpansiveSimpleProd`,
  `decidableIsTopologicallyTransitiveSimpleProd` (**Theorem 5**, `simpleiso`, `main.tex:1070`):
  computable decision procedures on `Fin m → S` (`S` finite non-abelian simple).

## Main results

- `decideExpansiveNonAbelianIS_eq_true_iff`, `decidableIsExpansiveSimpleProd`,
  `decidableIsTopologicallyTransitiveSimpleProd` (**Theorem 5**, `main.tex:1070`).
- `decideExpansiveAbelian_eq_true_iff`, `decidableIsExpansiveAbelian` (**Corollary 1**,
  `main.tex:926`).
- `decideInjective_eq_true_iff`, `decideExpansive_eq_true_iff`, `decidableIsExpansive`
  (**Theorem 7**, `main2`, `main.tex:1156`).
-/

public section

namespace Papers.arxiv_2510_14568

/-! ### Computable decision procedure on non-abelian invariantly simple groups -/

section NonAbelianDecision

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- Decidable predicate characterizing nontrivial normal subgroups of `G` as `Finset`s. -/
structure IsNontrivialNormalFinset (S : Finset G) : Prop where
  /-- `S` has at least two elements. -/
  one_lt_card : 1 < S.card
  /-- `1 ∈ S`. -/
  one_mem : (1 : G) ∈ S
  /-- `S` is closed under multiplication. -/
  mul_mem : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S
  /-- `S` is closed under inversion. -/
  inv_mem : ∀ a ∈ S, a⁻¹ ∈ S
  /-- `S` is closed under conjugation. -/
  conj_mem : ∀ n ∈ S, ∀ g : G, g * n * g⁻¹ ∈ S

omit [Fintype G] [DecidableEq G] in
theorem isNontrivialNormalFinset_iff (S : Finset G) :
    IsNontrivialNormalFinset S ↔
      1 < S.card ∧ (1 : G) ∈ S ∧ (∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) ∧
      (∀ a ∈ S, a⁻¹ ∈ S) ∧ (∀ n ∈ S, ∀ g : G, g * n * g⁻¹ ∈ S) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5⟩, fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

instance instDecidablePredIsNontrivialNormalFinset :
    DecidablePred (IsNontrivialNormalFinset (G := G)) := fun S ↦
  decidable_of_iff' _ (isNontrivialNormalFinset_iff S)

end NonAbelianDecision

/-- Computable finset of all nontrivial normal subgroups of `G`. -/
def nontrivialNormalFinsets (G : Type*) [Group G] [Fintype G] [DecidableEq G] :
    Finset (Finset G) :=
  Finset.univ.powerset.filter IsNontrivialNormalFinset

/-- Computable finset of all minimal nontrivial normal subgroups of `G`. -/
def minimalNormalFinsets (G : Type*) [Group G] [Fintype G] [DecidableEq G] :
    Finset (Finset G) :=
  (nontrivialNormalFinsets G).filter fun S ↦
    ¬ ∃ T ∈ nontrivialNormalFinsets G, T ⊂ S

section NonAbelianDecision

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- Decidable dependence relation: `L.compHom k (R)` does not centralize `T`. -/
def depRel {ρ : ℕ} (L : LocalGCA G ρ) (k : Fin (2 * ρ + 1)) (R T : Finset G) : Prop :=
  ∃ x ∈ R, ∃ y ∈ T, L.compHom k x * y ≠ y * L.compHom k x

instance instDecidableDepRel {ρ : ℕ} (L : LocalGCA G ρ) (k : Fin (2 * ρ + 1))
    (R T : Finset G) : Decidable (depRel L k R T) :=
  inferInstanceAs (Decidable (∃ x ∈ R, ∃ y ∈ T, L.compHom k x * y ≠ y * L.compHom k x))

/-- Computable injectivity check for a local GCA on a finite non-abelian invariantly simple
group `G`. -/
def decideInjectiveNonAbelianIS {ρ : ℕ} (L : LocalGCA G ρ) : Bool :=
  let M := minimalNormalFinsets G
  decide
    ((∀ T ∈ M, ((Finset.univ.product M).filter fun p ↦ depRel L p.1 p.2 T).card = 1) ∧
     (∀ R ∈ M, ∃ T ∈ M, ∃ k : Fin (2 * ρ + 1), depRel L k R T))

/-- One step of forward reachability along the factor dependence graph of `L`. -/
def orbitStep {ρ : ℕ} (L : LocalGCA G ρ) (M A : Finset (Finset G)) : Finset (Finset G) :=
  A ∪ M.filter fun R ↦ ∃ U ∈ A, ∃ k : Fin (2 * ρ + 1), depRel L k R U

/-- The unordered cycle orbit of `T ∈ minimalNormalFinsets G` under the coordinate permutation of
`L`, computed by `M.card` iterations of `orbitStep`. -/
def orbitFinset {ρ : ℕ} (L : LocalGCA G ρ) (T : Finset G) : Finset (Finset G) :=
  let M := minimalNormalFinsets G
  (orbitStep L M)^[M.card] {T}

/-- The shift offset `(k : ℤ) - ρ` associated to a minimal normal factor `U`. -/
def nodeShift {ρ : ℕ} (L : LocalGCA G ρ) (U : Finset G) : ℤ :=
  let M := minimalNormalFinsets G
  ∑ k : Fin (2 * ρ + 1), if (∃ R ∈ M, depRel L k R U) then (k : ℤ) - (ρ : ℤ) else 0

/-- Computable expansivity check for a local GCA on a finite non-abelian invariantly simple
group `G`. -/
def decideExpansiveNonAbelianIS {ρ : ℕ} (L : LocalGCA G ρ) : Bool :=
  let M := minimalNormalFinsets G
  decideInjectiveNonAbelianIS L &&
    decide (∀ T ∈ M, (∑ U ∈ orbitFinset L T, nodeShift L U) ≠ 0)

section NonAbelianSoundness

variable {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]

omit [DecidableEq G] [Finite S] [IsSimpleGroup S] in
private noncomputable def factorFinset {m : ℕ} (e : G ≃* (Fin m → S)) (t : Fin m) : Finset G := by
  classical
  exact Finset.univ.filter fun g ↦ ∀ j : Fin m, j ≠ t → e g j = 1

omit [DecidableEq G] [Finite S] [IsSimpleGroup S] in
private theorem mem_factorFinset {m : ℕ} (e : G ≃* (Fin m → S)) (t : Fin m) (g : G) :
    g ∈ factorFinset e t ↔ ∀ j : Fin m, j ≠ t → e g j = 1 := by
  classical
  simp [factorFinset]

omit [DecidableEq G] [Finite S] in
private theorem factorFinset_injective {m : ℕ} (e : G ≃* (Fin m → S)) :
    Function.Injective (factorFinset e) := by
  intro t₁ t₂ h
  by_contra hne
  obtain ⟨s₀, hs₀⟩ := exists_ne (1 : S)
  let g : G := e.symm (coordInclSimple t₁ s₀)
  have hg1 : g ∈ factorFinset e t₁ := (mem_factorFinset e t₁ g).mpr fun j hj ↦ by
    simp [g, coordInclSimple_apply, hj]
  rw [h, mem_factorFinset] at hg1
  have h1 := hg1 t₁ hne
  simp only [g, MulEquiv.apply_symm_apply, coordInclSimple_apply, ↓reduceIte] at h1
  exact hs₀ h1

omit [Finite S] in
private theorem minimalNormalFinsets_eq_image {m : ℕ}
    (hnonab : ¬ ∀ a b : S, a * b = b * a) (e : G ≃* (Fin m → S)) :
    minimalNormalFinsets G = Finset.univ.image (factorFinset e) := by
  classical
  have hcoord_mem : ∀ I : Finset (Fin m), I.Nonempty →
      (Finset.univ.filter fun g : G ↦ e g ∈ coordSubgroup I) ∈ nontrivialNormalFinsets G := by
    intro I ⟨i₀, hi₀⟩
    rw [nontrivialNormalFinsets, Finset.mem_filter]
    refine ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · obtain ⟨s₀, hs₀⟩ := exists_ne (1 : S)
      let g₀ : G := e.symm (coordInclSimple i₀ s₀)
      have h1_mem : (1 : G) ∈ Finset.univ.filter fun g : G ↦ e g ∈ coordSubgroup I := by
        simp [mem_coordSubgroup]
      have hg₀_mem : g₀ ∈ Finset.univ.filter fun g : G ↦ e g ∈ coordSubgroup I := by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, mem_coordSubgroup.mpr fun t ht ↦ ?_⟩
        have hne : t ≠ i₀ := fun h ↦ ht (h ▸ hi₀)
        simp [g₀, coordInclSimple_apply, hne]
      have hne1 : g₀ ≠ 1 := fun h ↦ by
        have := congrFun (congrArg e h) i₀
        simp only [g₀, MulEquiv.apply_symm_apply, coordInclSimple_apply, ↓reduceIte, map_one,
          Pi.one_apply] at this
        exact hs₀ this
      exact Finset.one_lt_card.mpr ⟨1, h1_mem, g₀, hg₀_mem, hne1.symm⟩
    · simp [mem_coordSubgroup]
    · intro a ha b hb
      rw [Finset.mem_filter] at ha hb ⊢
      exact ⟨Finset.mem_univ _, by rw [map_mul]; exact (coordSubgroup I).mul_mem ha.2 hb.2⟩
    · intro a ha
      rw [Finset.mem_filter] at ha ⊢
      exact ⟨Finset.mem_univ _, by rw [map_inv]; exact (coordSubgroup I).inv_mem ha.2⟩
    · intro n hn g
      rw [Finset.mem_filter] at hn ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [map_mul, map_mul, map_inv]
      exact (coordSubgroup_normal I).conj_mem (e n) hn.2 (e g)
  have hfactor_eq : ∀ t : Fin m,
      factorFinset e t =
        Finset.univ.filter fun g : G ↦ e g ∈ coordSubgroup ({t} : Finset (Fin m)) :=
    fun t ↦ by
      ext g
      rw [mem_factorFinset, Finset.mem_filter]
      simp [mem_coordSubgroup]
  have hnorm_classify : ∀ T ∈ nontrivialNormalFinsets G,
      ∃ I : Finset (Fin m), I.Nonempty ∧
        T = Finset.univ.filter fun g : G ↦ e g ∈ coordSubgroup I := by
    intro T hT
    have hTn : IsNontrivialNormalFinset T := (Finset.mem_filter.mp hT).2
    let H : Subgroup G := finsetToSubgroup T hTn.one_mem hTn.mul_mem hTn.inv_mem
    have hH_norm : H.Normal := ⟨fun n hn g ↦
      (mem_finsetToSubgroup _ _ _ _ _).mpr
        (hTn.conj_mem n ((mem_finsetToSubgroup _ _ _ _ _).mp hn) g)⟩
    let N : Subgroup (Fin m → S) := H.map e.toMonoidHom
    have hN_norm : N.Normal := hH_norm.map e.toMonoidHom e.surjective
    obtain ⟨I, hI⟩ := normal_subgroup_eq_coordSubgroup ‹IsSimpleGroup S› hnonab N
    have hTeq : T = Finset.univ.filter fun g : G ↦ e g ∈ coordSubgroup I := by
      ext g
      rw [Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, ← hI, N, Subgroup.mem_map]
      constructor
      · intro hg; exact ⟨g, (mem_finsetToSubgroup _ _ _ _ _).mpr hg, rfl⟩
      · rintro ⟨x, hx, hxe⟩
        rw [← e.injective hxe]
        exact (mem_finsetToSubgroup _ _ _ _ _).mp hx
    have hIne : I.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hsub : T ⊆ {1} := by
        intro g hg
        rw [hTeq, Finset.mem_filter] at hg
        rw [Finset.mem_singleton]
        apply e.injective
        rw [map_one]
        ext t
        exact mem_coordSubgroup.mp hg.2 t (by simp [hempty])
      have hle := Finset.card_le_card hsub
      simp only [Finset.card_singleton] at hle
      have := hTn.one_lt_card
      omega
    exact ⟨I, hIne, hTeq⟩
  ext F
  rw [minimalNormalFinsets, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨hFmem, hFmin⟩
    obtain ⟨I, ⟨t₀, ht₀⟩, hFeq⟩ := hnorm_classify F hFmem
    have hIeq : I = {t₀} := by
      by_contra hne
      have hsub : ({t₀} : Finset (Fin m)) ⊂ I :=
        Finset.ssubset_iff_subset_ne.mpr ⟨Finset.singleton_subset_iff.mpr ht₀, Ne.symm hne⟩
      have hFsub : factorFinset e t₀ ⊂ F := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨?_, ?_⟩
        · intro g hg
          rw [hfactor_eq, Finset.mem_filter] at hg
          rw [hFeq, Finset.mem_filter]
          exact ⟨Finset.mem_univ _, mem_coordSubgroup.mpr fun t ht ↦
            mem_coordSubgroup.mp hg.2 t fun hmem ↦ ht (hsub.1 hmem)⟩
        · intro heq
          obtain ⟨t₁, ht₁I, ht₁ne⟩ := Finset.exists_of_ssubset hsub
          obtain ⟨s₀, hs₀⟩ := exists_ne (1 : S)
          let g₁ : G := e.symm (coordInclSimple t₁ s₀)
          have hg₁F : g₁ ∈ F := by
            rw [hFeq, Finset.mem_filter]
            refine ⟨Finset.mem_univ _, mem_coordSubgroup.mpr fun t ht ↦ ?_⟩
            have hne1 : t ≠ t₁ := fun h ↦ ht (h ▸ ht₁I)
            simp [g₁, coordInclSimple_apply, hne1]
          rw [← heq, mem_factorFinset] at hg₁F
          have h1 := hg₁F t₁ (by simpa [Finset.mem_singleton] using ht₁ne)
          simp only [g₁, MulEquiv.apply_symm_apply, coordInclSimple_apply, ↓reduceIte] at h1
          exact hs₀ h1
      exact hFmin ⟨factorFinset e t₀,
        by rw [hfactor_eq]; exact hcoord_mem {t₀} ⟨t₀, Finset.mem_singleton_self t₀⟩, hFsub⟩
    exact ⟨t₀, Finset.mem_univ t₀, by rw [hfactor_eq, ← hIeq, ← hFeq]⟩
  · rintro ⟨t, _, rfl⟩
    refine ⟨by rw [hfactor_eq]; exact hcoord_mem {t} ⟨t, Finset.mem_singleton_self t⟩, ?_⟩
    rintro ⟨T, hTmem, hTssub⟩
    obtain ⟨I, ⟨t₁, ht₁⟩, rfl⟩ := hnorm_classify T hTmem
    have ht1_eq : t₁ = t := by
      by_contra hne
      obtain ⟨s₀, hs₀⟩ := exists_ne (1 : S)
      let g₁ : G := e.symm (coordInclSimple t₁ s₀)
      have hg₁T : g₁ ∈ Finset.univ.filter fun g : G ↦ e g ∈ coordSubgroup I := by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, mem_coordSubgroup.mpr fun j hj ↦ ?_⟩
        have hne1 : j ≠ t₁ := fun h ↦ hj (h ▸ ht₁)
        simp [g₁, coordInclSimple_apply, hne1]
      have hg₁F := hTssub.1 hg₁T
      rw [mem_factorFinset] at hg₁F
      have h1 := hg₁F t₁ hne
      simp only [g₁, MulEquiv.apply_symm_apply, coordInclSimple_apply, ↓reduceIte] at h1
      exact hs₀ h1
    subst ht1_eq
    have hsup : factorFinset e t₁ ⊆ Finset.univ.filter fun g : G ↦ e g ∈ coordSubgroup I := by
      intro g hg
      rw [hfactor_eq, Finset.mem_filter] at hg
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, mem_coordSubgroup.mpr fun j hj ↦
        mem_coordSubgroup.mp hg.2 j fun hmem ↦
          hj (by rw [Finset.mem_singleton.mp hmem]; exact ht₁)⟩
    exact hTssub.2 hsup

omit [DecidableEq G] in
private theorem depRel_iff_alpha_ne_one {m ρ : ℕ}
    (hnonab : ¬ ∀ a b : S, a * b = b * a) (e : G ≃* (Fin m → S))
    (L : LocalGCA G ρ) (k : Fin (2 * ρ + 1)) (r' t : Fin m) :
    depRel L k (factorFinset e r') (factorFinset e t) ↔
      (coordProjSimple t).comp (((L.mapEquiv e).compHom k).comp (coordInclSimple r')) ≠ 1 := by
  classical
  let α : S →* S :=
    (coordProjSimple t).comp (((L.mapEquiv e).compHom k).comp (coordInclSimple r'))
  constructor
  · rintro ⟨x, hx, y, hy, hne⟩ hα1
    apply hne
    apply e.injective
    rw [map_mul, map_mul]
    ext j
    rw [Pi.mul_apply, Pi.mul_apply]
    by_cases hjt : j = t
    · subst hjt
      have hx_eq : e x = coordInclSimple r' (e x r') := by
        ext u
        by_cases hur : u = r'
        · subst hur; simp [coordInclSimple_apply]
        · simp [coordInclSimple_apply, hur, (mem_factorFinset e r' x).mp hx u hur]
      have hval : e (L.compHom k x) j = 1 := by
        have h1 : e (L.compHom k x) = (L.mapEquiv e).compHom k (e x) := by
          rw [LocalGCA.mapEquiv_compHom, MulEquiv.symm_apply_apply]
        rw [h1, hx_eq]
        have hα_app : ((L.mapEquiv e).compHom k) (coordInclSimple r' (e x r')) j = α (e x r') := by
          simp only [α, MonoidHom.comp_apply, coordProjSimple_apply]
        rw [hα_app]
        simp only [α, hα1]; rfl
      rw [hval, one_mul, mul_one]
    · have hy1 : e y j = 1 := (mem_factorFinset e t y).mp hy j hjt
      rw [hy1, mul_one, one_mul]
  · intro hαne
    have hker_ne : α.ker ≠ ⊤ := fun htop ↦ hαne (by
      ext s; exact MonoidHom.mem_ker.mp (by rw [htop]; trivial))
    have hker_bot : α.ker = ⊥ := α.normal_ker.eq_bot_or_eq_top.resolve_right hker_ne
    have hinj : Function.Injective α := (MonoidHom.ker_eq_bot_iff α).mp hker_bot
    have hsurj : Function.Surjective α := Finite.surjective_of_injective hinj
    have hex_nc : ∃ a b : S, a * b ≠ b * a := by
      by_contra hall; push Not at hall; exact hnonab hall
    obtain ⟨a, b, hab⟩ := hex_nc
    obtain ⟨s₀, hs₀⟩ := hsurj a
    let x : G := e.symm (coordInclSimple r' s₀)
    let y : G := e.symm (coordInclSimple t b)
    have hx : x ∈ factorFinset e r' := (mem_factorFinset e r' x).mpr fun j hj ↦ by
      simp [x, coordInclSimple_apply, hj]
    have hy : y ∈ factorFinset e t := (mem_factorFinset e t y).mpr fun j hj ↦ by
      simp [y, coordInclSimple_apply, hj]
    refine ⟨x, hx, y, hy, fun hcomm ↦ hab ?_⟩
    have hcoord := congrFun (congrArg e hcomm) t
    rw [map_mul, map_mul, Pi.mul_apply, Pi.mul_apply] at hcoord
    have hxval : e (L.compHom k x) t = a := by
      have h1 : e (L.compHom k x) = (L.mapEquiv e).compHom k (e x) := by
        rw [LocalGCA.mapEquiv_compHom, MulEquiv.symm_apply_apply]
      rw [h1]
      simpa only [x, MulEquiv.apply_symm_apply, α, MonoidHom.comp_apply,
        coordProjSimple_apply] using hs₀
    have hyval : e y t = b := by simp [y, coordInclSimple_apply]
    rwa [hxval, hyval] at hcoord

omit [Finite S] in
private theorem alpha_eq_of_structure {m ρ : ℕ}
    (L' : LocalGCA (Fin m → S) ρ)
    (r : Equiv.Perm (Fin m)) (shift : Fin m → ℤ) (θ : Fin m → MulAut S)
    (hF : ∀ c z t, L'.toGCA c z t = θ t (c (z + shift t) (r t))) :
    (∀ t : Fin m, ∃ k : Fin (2 * ρ + 1), (k : ℤ) - (ρ : ℤ) = shift t) ∧
    (∀ (k : Fin (2 * ρ + 1)) (r' t : Fin m),
      (coordProjSimple t).comp ((L'.compHom k).comp (coordInclSimple r')) ≠ 1 ↔
        (k : ℤ) - (ρ : ℤ) = shift t ∧ r' = r t) := by
  have heval_spike : ∀ (k : Fin (2 * ρ + 1)) (r' t : Fin m) (s : S),
      L'.compHom k (coordInclSimple r' s) t =
        if (k : ℤ) - (ρ : ℤ) = shift t ∧ r' = r t then θ t s else 1 := by
    intro k r' t s
    let c : ℤ → Fin m → S := fun w j ↦ if w = (k : ℤ) - (ρ : ℤ) ∧ j = r' then s else 1
    have h1 : L'.toGCA c 0 t = L'.compHom k (coordInclSimple r' s) t := by
      rw [LocalGCA.toGCA_apply, L'.localRule_eq_prod_compHom]
      have hprod : ∀ l : List (Fin (2 * ρ + 1)), l.Nodup →
          ((l.map fun j ↦ L'.compHom j (LocalGCA.window ρ c 0 j)).prod) t =
          if k ∈ l then L'.compHom k (coordInclSimple r' s) t else 1 := by
        intro l hnd
        induction l with
        | nil => simp
        | cons j l ih =>
          rw [List.nodup_cons] at hnd
          rw [List.map_cons, List.prod_cons, Pi.mul_apply, ih hnd.2]
          by_cases hjk : j = k
          · subst hjk
            have hw : LocalGCA.window ρ c 0 j = coordInclSimple r' s := by
              ext u; rw [LocalGCA.window_apply]; simp [c, coordInclSimple_apply]
            rw [hw]; simp [hnd.1]
          · have hw : LocalGCA.window ρ c 0 j = 1 := by
              ext u; rw [LocalGCA.window_apply]
              have hne : (j : ℤ) - (ρ : ℤ) ≠ (k : ℤ) - (ρ : ℤ) := by
                intro hEq; apply hjk; ext; omega
              simp [c, hne]
            rw [hw, map_one, Pi.one_apply, one_mul]; simp [Ne.symm hjk]
      rw [hprod (List.finRange (2 * ρ + 1)) (List.nodup_finRange _)]
      simp [List.mem_finRange]
    rw [← h1, hF c 0 t, zero_add]
    dsimp only [c]
    by_cases hcond : (k : ℤ) - (ρ : ℤ) = shift t ∧ r' = r t
    · rcases hcond with ⟨hk, hr⟩
      simp only [hk, hr, and_self, ↓reduceIte]
    · have hnot : ¬ (shift t = (k : ℤ) - (ρ : ℤ) ∧ r t = r') := fun h ↦
        hcond ⟨h.1.symm, h.2.symm⟩
      simp only [hnot, ↓reduceIte, map_one, hcond]
  constructor
  · intro t
    obtain ⟨s₀, hs₀⟩ := exists_ne (1 : S)
    by_contra hno
    push Not at hno
    let c : ℤ → Fin m → S := fun w j ↦ if w = shift t ∧ j = r t then s₀ else 1
    have hw1 : LocalGCA.window ρ c 0 = 1 := by
      ext k j
      rw [LocalGCA.window_apply]
      have hne : (k : ℤ) - (ρ : ℤ) ≠ shift t := hno k
      simp [c, hne]
    have hval1 : L'.toGCA c 0 t = 1 := by
      rw [LocalGCA.toGCA_apply, hw1, map_one]; rfl
    have hval2 : L'.toGCA c 0 t = θ t s₀ := by
      rw [hF c 0 t, zero_add]; simp [c]
    exact hs₀ ((θ t).injective (by rw [← hval2, hval1, map_one]))
  · intro k r' t
    constructor
    · intro hne
      by_contra hnot
      apply hne
      ext s
      simp only [MonoidHom.comp_apply, coordProjSimple_apply, MonoidHom.one_apply]
      rw [heval_spike]; simp [hnot]
    · rintro ⟨hk, hr⟩ h1
      obtain ⟨s₀, hs₀⟩ := exists_ne (1 : S)
      have h0 : L'.compHom k (coordInclSimple r' s₀) t = 1 := by
        have hcomp := congrArg (fun f : S →* S ↦ f s₀) h1
        simpa only [MonoidHom.comp_apply, coordProjSimple_apply, MonoidHom.one_apply] using hcomp
      rw [heval_spike] at h0
      simp only [hk, hr, and_self, ↓reduceIte] at h0
      exact hs₀ ((θ t).injective (h0.trans (map_one (θ t)).symm))

private theorem decideInjectiveNonAbelianIS_eq_true_iff_of_equiv {m ρ : ℕ}
    (hnonab : ¬ ∀ a b : S, a * b = b * a) (e : G ≃* (Fin m → S))
    (L : LocalGCA G ρ) :
    decideInjectiveNonAbelianIS L = true ↔ Function.Injective L.toGCA := by
  classical
  let L' : LocalGCA (Fin m → S) ρ := L.mapEquiv e
  let α : Fin (2 * ρ + 1) → Fin m → Fin m → (S →* S) := fun k r' t ↦
    (coordProjSimple t).comp ((L'.compHom k).comp (coordInclSimple r'))
  have hM_eq : minimalNormalFinsets G = Finset.univ.image (factorFinset e) :=
    minimalNormalFinsets_eq_image hnonab e
  have hfinj := factorFinset_injective e
  have hdep_iff : ∀ k r' t, depRel L k (factorFinset e r') (factorFinset e t) ↔ α k r' t ≠ 1 :=
    fun k r' t ↦ depRel_iff_alpha_ne_one hnonab e L k r' t
  have hcard_filter : ∀ t : Fin m,
      ((Finset.univ : Finset (Fin (2 * ρ + 1) × Fin m)).filter
        fun p ↦ α p.1 p.2 t ≠ 1).card =
      ((Finset.univ.product (minimalNormalFinsets G)).filter
        fun p ↦ depRel L p.1 p.2 (factorFinset e t)).card := by
    intro t
    refine Finset.card_bij (fun p _ ↦ (p.1, factorFinset e p.2)) ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter] at hp ⊢
      refine ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, by
        rw [hM_eq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩, ?_⟩
      exact (hdep_iff p.1 p.2 t).mpr hp.2
    · intro p₁ _ p₂ _ heq
      exact Prod.ext (Prod.mk.inj heq).1 (hfinj (Prod.mk.inj heq).2)
    · intro q hq
      rw [Finset.mem_filter] at hq
      have hq1 : q.2 ∈ minimalNormalFinsets G := (Finset.mem_product.mp hq.1).2
      rw [hM_eq, Finset.mem_image] at hq1
      rcases hq1 with ⟨r', _, hr'⟩
      refine ⟨(q.1, r'), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · exact (hdep_iff q.1 r' t).mp (hr' ▸ hq.2)
      · exact Prod.ext rfl hr'
  unfold decideInjectiveNonAbelianIS
  rw [decide_eq_true_iff]
  constructor
  · rintro ⟨huniq, hsurj⟩
    have hex_uniq : ∀ t : Fin m, ∃! p : Fin (2 * ρ + 1) × Fin m, α p.1 p.2 t ≠ 1 := by
      intro t
      have hcard1 : ((Finset.univ : Finset (Fin (2 * ρ + 1) × Fin m)).filter
          fun p ↦ α p.1 p.2 t ≠ 1).card = 1 := by
        rw [hcard_filter t]
        exact huniq (factorFinset e t)
          (by rw [hM_eq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _))
      obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hcard1
      have hmem_p : p ∈ ((Finset.univ : Finset (Fin (2 * ρ + 1) × Fin m)).filter
          fun p ↦ α p.1 p.2 t ≠ 1) := by
        rw [hp]; exact Finset.mem_singleton_self p
      refine ⟨p, (Finset.mem_filter.mp hmem_p).2, ?_⟩
      intro q hq
      have hmem : q ∈ ({p} : Finset _) := by
        rw [← hp, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hq⟩
      exact Finset.mem_singleton.mp hmem
    choose pOf hpOf hpOf_uniq using hex_uniq
    let kOf : Fin m → Fin (2 * ρ + 1) := fun t ↦ (pOf t).1
    let rOf : Fin m → Fin m := fun t ↦ (pOf t).2
    have hr_surj : Function.Surjective rOf := by
      intro r'
      obtain ⟨T, hTmem, k, hdep⟩ := hsurj (factorFinset e r')
        (by rw [hM_eq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _))
      rw [hM_eq, Finset.mem_image] at hTmem
      rcases hTmem with ⟨t, _, rfl⟩
      have hαne := (hdep_iff k r' t).mp hdep
      have hp := hpOf_uniq t (k, r') hαne
      exact ⟨t, congrArg Prod.snd hp.symm⟩
    have hr_bij : Function.Bijective rOf :=
      ⟨Finite.injective_iff_surjective.mpr hr_surj, hr_surj⟩
    have hα_bij : ∀ t : Fin m, Function.Bijective (α (kOf t) (rOf t) t) := fun t ↦ by
      have hker_ne : (α (kOf t) (rOf t) t).ker ≠ ⊤ := fun htop ↦ hpOf t (by
        ext s; exact MonoidHom.mem_ker.mp (by rw [htop]; trivial))
      have hker_bot : (α (kOf t) (rOf t) t).ker = ⊥ :=
        (α (kOf t) (rOf t) t).normal_ker.eq_bot_or_eq_top.resolve_right hker_ne
      have hinj_α : Function.Injective (α (kOf t) (rOf t) t) :=
        (MonoidHom.ker_eq_bot_iff _).mp hker_bot
      exact ⟨hinj_α, Finite.surjective_of_injective hinj_α⟩
    have hcomp_prod : ∀ (k : Fin (2 * ρ + 1)) (g : Fin m → S),
        L'.compHom k g =
          ((List.finRange m).map fun r' ↦ L'.compHom k (coordInclSimple r' (g r'))).prod := by
      intro k g
      have hg_eq : g = ((List.finRange m).map fun r' ↦ coordInclSimple r' (g r')).prod := by
        ext j
        have hprod : ∀ (l : List (Fin m)), l.Nodup →
            ((l.map fun r' ↦ coordInclSimple r' (g r')).prod) j = if j ∈ l then g j else 1 := by
          intro l hnd
          induction l with
          | nil => simp
          | cons a l ih =>
            rw [List.nodup_cons] at hnd
            rw [List.map_cons, List.prod_cons, Pi.mul_apply, ih hnd.2]
            by_cases hja : j = a
            · subst hja; simp [coordInclSimple_apply, hnd.1]
            · simp [coordInclSimple_apply, hja]
        rw [hprod (List.finRange m) (List.nodup_finRange m)]
        simp [List.mem_finRange]
      conv_lhs => rw [hg_eq]
      rw [map_list_prod, List.map_map]; rfl
    have hformula : ∀ (c : ℤ → Fin m → S) (z : ℤ) (t : Fin m),
        L'.toGCA c z t = α (kOf t) (rOf t) t (c (z + ((kOf t : ℤ) - (ρ : ℤ))) (rOf t)) := by
      intro c z t
      rw [LocalGCA.toGCA_apply, L'.localRule_eq_prod_compHom]
      have houter : ∀ l : List (Fin (2 * ρ + 1)), l.Nodup →
          ((l.map fun k ↦ L'.compHom k (LocalGCA.window ρ c z k)).prod) t =
          if kOf t ∈ l then α (kOf t) (rOf t) t (LocalGCA.window ρ c z (kOf t) (rOf t))
          else 1 := by
        intro l hnd
        induction l with
        | nil => simp
        | cons k l ih =>
          rw [List.nodup_cons] at hnd
          rw [List.map_cons, List.prod_cons, Pi.mul_apply, ih hnd.2]
          have hinner : ∀ l' : List (Fin m), l'.Nodup →
              ((l'.map fun r' ↦
                L'.compHom k (coordInclSimple r' (LocalGCA.window ρ c z k r'))).prod) t =
              if k = kOf t ∧ rOf t ∈ l' then
                α (kOf t) (rOf t) t (LocalGCA.window ρ c z (kOf t) (rOf t))
              else 1 := by
            intro l' hnd'
            induction l' with
            | nil => simp
            | cons r' l' ihr =>
              rw [List.nodup_cons] at hnd'
              rw [List.map_cons, List.prod_cons, Pi.mul_apply, ihr hnd'.2]
              by_cases hkr : (k, r') = pOf t
              · have hk_eq : k = kOf t := congrArg Prod.fst hkr
                have hr_eq : r' = rOf t := congrArg Prod.snd hkr
                subst hk_eq; subst hr_eq
                have hnot : rOf t ∉ l' := hnd'.1
                simp only [List.mem_cons, true_or, and_self, ↓reduceIte, hnot, and_false, mul_one]
                simp only [α, MonoidHom.comp_apply, coordProjSimple_apply]
              · have hα1 : α k r' t = 1 := by
                  by_contra hne; exact hkr (hpOf_uniq t (k, r') hne)
                have hval :
                    L'.compHom k (coordInclSimple r' (LocalGCA.window ρ c z k r')) t = 1 := by
                  have hcomp : L'.compHom k (coordInclSimple r' (LocalGCA.window ρ c z k r')) t =
                      α k r' t (LocalGCA.window ρ c z k r') := by
                    simp only [α, MonoidHom.comp_apply, coordProjSimple_apply]
                  rw [hcomp, hα1]; rfl
                rw [hval, one_mul]
                by_cases hcond : k = kOf t ∧ rOf t = r'
                · exact absurd (Prod.ext hcond.1 hcond.2.symm) hkr
                · simp only [List.mem_cons]
                  by_cases hk : k = kOf t
                  · have hne_r : rOf t ≠ r' := fun h ↦ hcond ⟨hk, h⟩
                    simp [hk, hne_r]
                  · simp [hk]
          rw [hcomp_prod, hinner (List.finRange m) (List.nodup_finRange m)]
          by_cases hk : k = kOf t
          · subst hk; simp [List.mem_finRange, hnd.1]
          · simp [hk, Ne.symm hk]
      rw [houter (List.finRange (2 * ρ + 1)) (List.nodup_finRange _)]
      simp [List.mem_finRange, LocalGCA.window_apply]
    have hL'_inj : Function.Injective L'.toGCA := by
      intro c₁ c₂ heq
      ext z r'
      obtain ⟨t, ht⟩ := hr_surj r'
      subst ht
      have h1 := congrFun (congrFun heq (z - ((kOf t : ℤ) - (ρ : ℤ)))) t
      rw [hformula, hformula] at h1
      have harg : z - ((kOf t : ℤ) - (ρ : ℤ)) + ((kOf t : ℤ) - (ρ : ℤ)) = z := by omega
      rw [harg] at h1
      exact (hα_bij t).1 h1
    rwa [show L'.toGCA = L.toGCA.mapEquiv e from L.mapEquiv_toGCA e,
      GCA.mapEquiv_injective_iff] at hL'_inj
  · intro hinj
    have hL'_inj : Function.Injective L'.toGCA := by
      rw [show L'.toGCA = L.toGCA.mapEquiv e from L.mapEquiv_toGCA e,
        GCA.mapEquiv_injective_iff]
      exact hinj
    obtain ⟨r, shift, θ, hF⟩ := simpleProd_gca_structure ‹IsSimpleGroup S› hnonab L'.toGCA hL'_inj
    obtain ⟨hk_ex, hα_iff⟩ := alpha_eq_of_structure L' r shift θ hF
    refine ⟨?_, ?_⟩
    · intro T hTmem
      rw [hM_eq, Finset.mem_image] at hTmem
      rcases hTmem with ⟨t, _, rfl⟩
      rw [← hcard_filter t]
      obtain ⟨k₀, hk₀⟩ := hk_ex t
      have hsing : ((Finset.univ : Finset (Fin (2 * ρ + 1) × Fin m)).filter
          fun p ↦ α p.1 p.2 t ≠ 1) = {(k₀, r t)} := by
        ext p
        rw [Finset.mem_filter, Finset.mem_singleton]
        simp only [Finset.mem_univ, true_and, α, hα_iff p.1 p.2 t, Prod.ext_iff]
        constructor
        · rintro ⟨hk, hr⟩
          refine ⟨Fin.ext ?_, hr⟩
          have : (p.1 : ℤ) = (k₀ : ℤ) := by omega
          exact_mod_cast this
        · rintro ⟨hk, hr⟩; rw [hk, hr]; exact ⟨hk₀, rfl⟩
      rw [hsing, Finset.card_singleton]
    · intro R hRmem
      rw [hM_eq, Finset.mem_image] at hRmem
      rcases hRmem with ⟨r', _, rfl⟩
      let t := r.symm r'
      obtain ⟨k₀, hk₀⟩ := hk_ex t
      refine ⟨factorFinset e t,
        by rw [hM_eq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _), k₀, ?_⟩
      rw [hdep_iff]
      exact (hα_iff k₀ r' t).mpr ⟨hk₀, by simp [t]⟩

private theorem decideExpansiveNonAbelianIS_eq_true_iff_of_equiv {m ρ : ℕ}
    (hnonab : ¬ ∀ a b : S, a * b = b * a) (e : G ≃* (Fin m → S))
    (L : LocalGCA G ρ) :
    decideExpansiveNonAbelianIS L = true ↔ L.toGCA.IsExpansive := by
  classical
  let L' : LocalGCA (Fin m → S) ρ := L.mapEquiv e
  have hM_eq : minimalNormalFinsets G = Finset.univ.image (factorFinset e) :=
    minimalNormalFinsets_eq_image hnonab e
  have hfinj := factorFinset_injective e
  have hdep_iff : ∀ k r' t, depRel L k (factorFinset e r') (factorFinset e t) ↔
      (coordProjSimple t).comp ((L'.compHom k).comp (coordInclSimple r')) ≠ 1 :=
    fun k r' t ↦ depRel_iff_alpha_ne_one hnonab e L k r' t
  unfold decideExpansiveNonAbelianIS
  rw [Bool.and_eq_true, decide_eq_true_iff,
    decideInjectiveNonAbelianIS_eq_true_iff_of_equiv hnonab e L]
  by_cases hinj : Function.Injective L.toGCA
  · simp only [hinj, true_and]
    have hL'_inj : Function.Injective L'.toGCA := by
      rw [show L'.toGCA = L.toGCA.mapEquiv e from L.mapEquiv_toGCA e,
        GCA.mapEquiv_injective_iff]
      exact hinj
    obtain ⟨r, shift, θ, hF⟩ := simpleProd_gca_structure ‹IsSimpleGroup S› hnonab L'.toGCA hL'_inj
    obtain ⟨hk_ex, hα_iff⟩ := alpha_eq_of_structure L' r shift θ hF
    have hstep_eq : ∀ u : Fin m, ∀ R ∈ minimalNormalFinsets G,
        (∃ k : Fin (2 * ρ + 1), depRel L k R (factorFinset e u)) ↔ R = factorFinset e (r u) := by
      intro u R hRmem
      rw [hM_eq, Finset.mem_image] at hRmem
      rcases hRmem with ⟨r', _, rfl⟩
      constructor
      · rintro ⟨k, hk⟩
        have := (hα_iff k r' u).mp ((hdep_iff k r' u).mp hk)
        rw [this.2]
      · intro hEq
        obtain ⟨k₀, hk₀⟩ := hk_ex u
        refine ⟨k₀, (hdep_iff k₀ r' u).mpr ((hα_iff k₀ r' u).mpr ⟨hk₀, hfinj hEq⟩)⟩
    have horbit_iter : ∀ (d : ℕ) (t : Fin m),
        (orbitStep L (minimalNormalFinsets G))^[d] {factorFinset e t} =
          (Finset.range (d + 1)).image fun s ↦ factorFinset e (r^[s] t) := by
      intro d t
      induction d with
      | zero => simp
      | succ d ih =>
        rw [Function.iterate_succ_apply', ih]
        unfold orbitStep
        ext F
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_image, Finset.mem_image]
        constructor
        · rintro (⟨s, hs, rfl⟩ | ⟨hFmem, U, hUmem, k, hdep⟩)
          · exact ⟨s, Finset.mem_range.mpr (by have := Finset.mem_range.mp hs; omega), rfl⟩
          · rw [Finset.mem_image] at hUmem
            rcases hUmem with ⟨s, hs, rfl⟩
            have hFeq : F = factorFinset e (r (r^[s] t)) :=
              (hstep_eq (r^[s] t) F hFmem).mp ⟨k, hdep⟩
            refine ⟨s + 1, Finset.mem_range.mpr (by have := Finset.mem_range.mp hs; omega), ?_⟩
            rw [Function.iterate_succ_apply', hFeq]
        · rintro ⟨s, hs, rfl⟩
          have hs_lt := Finset.mem_range.mp hs
          by_cases hlast : s < d + 1
          · exact Or.inl ⟨s, Finset.mem_range.mpr hlast, rfl⟩
          · right
            have hs_eq : s = d + 1 := by omega
            subst hs_eq
            have hFmem : factorFinset e (r^[d + 1] t) ∈ minimalNormalFinsets G := by
              rw [hM_eq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
            refine ⟨hFmem, factorFinset e (r^[d] t),
              Finset.mem_image.mpr ⟨d, Finset.mem_range.mpr (by omega), rfl⟩, ?_⟩
            exact (hstep_eq (r^[d] t) _ hFmem).mpr (by rw [Function.iterate_succ_apply'])
    have hM_card : (minimalNormalFinsets G).card = m := by
      rw [hM_eq, Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]
    have hper_le : ∀ t : Fin m, Function.minimalPeriod r t ≤ m := fun t ↦ by
      let f : Fin (Function.minimalPeriod r t) → Fin m := fun k ↦ r^[k.1] t
      have haux : ∀ a b : Fin (Function.minimalPeriod r t), f a = f b → a.1 < b.1 → False := by
        intro a b hab hlt
        have hper_diff : Function.IsPeriodicPt r (b.1 - a.1) t := by
          have h1 : r^[a.1] (r^[b.1 - a.1] t) = r^[a.1] t := by
            rw [← Function.iterate_add_apply, Nat.add_sub_cancel' (le_of_lt hlt)]
            exact hab.symm
          exact (r.injective.iterate a.1) h1
        have hpos_diff : 0 < b.1 - a.1 := by omega
        have hdvd_diff : Function.minimalPeriod r t ∣ b.1 - a.1 :=
          Function.IsPeriodicPt.minimalPeriod_dvd hper_diff
        have hle_diff := Nat.le_of_dvd hpos_diff hdvd_diff
        have hb_lt := b.isLt
        omega
      have hfi : Function.Injective f := fun a b hab ↦ by
        rcases lt_trichotomy a.1 b.1 with hlt | heq | hgt
        · exact absurd hlt (haux a b hab)
        · exact Fin.ext heq
        · exact absurd hgt (haux b a hab.symm)
      simpa using Fintype.card_le_of_injective f hfi
    have hper_pos : ∀ t : Fin m, 0 < Function.minimalPeriod r t := fun t ↦ by
      have hper : t ∈ Function.periodicPts r := ⟨orderOf r, orderOf_pos r, by
        change (r ^ orderOf r) t = t; rw [pow_orderOf_eq_one]; rfl⟩
      exact Function.minimalPeriod_pos_of_mem_periodicPts hper
    have horbit_eq : ∀ t : Fin m,
        orbitFinset L (factorFinset e t) =
          (Finset.range (Function.minimalPeriod r t)).image fun s ↦ factorFinset e (r^[s] t) := by
      intro t
      unfold orbitFinset
      rw [horbit_iter, hM_card]
      ext F
      rw [Finset.mem_image, Finset.mem_image]
      constructor
      · rintro ⟨s, _, rfl⟩
        let Lp := Function.minimalPeriod r t
        refine ⟨s % Lp, Finset.mem_range.mpr (Nat.mod_lt s (hper_pos t)), ?_⟩
        congr 1
        have hdiv : s / Lp * Lp + s % Lp = s := by rw [mul_comm]; exact Nat.div_add_mod s Lp
        conv_rhs => rw [← hdiv, add_comm, Function.iterate_add_apply, mul_comm,
          (Function.isPeriodicPt_minimalPeriod r t).mul_const]
      · rintro ⟨s, hs, rfl⟩
        have hs_lt := Finset.mem_range.mp hs
        have hle := hper_le t
        exact ⟨s, Finset.mem_range.mpr (by omega), rfl⟩
    have hnode_eq : ∀ u : Fin m, nodeShift L (factorFinset e u) = shift u := by
      intro u
      obtain ⟨k₀, hk₀⟩ := hk_ex u
      unfold nodeShift
      rw [Finset.sum_eq_single k₀]
      · have hex : ∃ R ∈ minimalNormalFinsets G, depRel L k₀ R (factorFinset e u) :=
          ⟨factorFinset e (r u), by rw [hM_eq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _),
            (hdep_iff k₀ (r u) u).mpr ((hα_iff k₀ (r u) u).mpr ⟨hk₀, rfl⟩)⟩
        simp only [hex, ↓reduceIte, hk₀]
      · intro k _ hkk₀
        have hno : ¬ ∃ R ∈ minimalNormalFinsets G, depRel L k R (factorFinset e u) := by
          rintro ⟨R, hRmem, hdep⟩
          rw [hM_eq, Finset.mem_image] at hRmem
          rcases hRmem with ⟨r', _, rfl⟩
          have hk_eq := ((hα_iff k r' u).mp ((hdep_iff k r' u).mp hdep)).1
          apply hkk₀
          ext
          have : (k : ℤ) = (k₀ : ℤ) := by omega
          exact_mod_cast this
        simp only [hno, ↓reduceIte]
      · intro h; exact absurd (Finset.mem_univ k₀) h
    have hsum_eq : ∀ t : Fin m,
        (∑ U ∈ orbitFinset L (factorFinset e t), nodeShift L U) = cycleShift r shift t := by
      intro t
      rw [horbit_eq t, cycleShift_eq, Finset.sum_image]
      · refine Finset.sum_congr rfl fun s _ ↦ hnode_eq (r^[s] t)
      · intro a ha b hb hab
        have ha_lt := Finset.mem_range.mp ha
        have hb_lt := Finset.mem_range.mp hb
        have hiter_eq : r^[a] t = r^[b] t := hfinj hab
        have haux : ∀ x y : ℕ, x < Function.minimalPeriod r t → y < Function.minimalPeriod r t →
            r^[x] t = r^[y] t → x < y → False := by
          intro x y _ hy hxy hlt
          have hper_diff : Function.IsPeriodicPt r (y - x) t := by
            have h1 : r^[x] (r^[y - x] t) = r^[x] t := by
              rw [← Function.iterate_add_apply, Nat.add_sub_cancel' (le_of_lt hlt)]
              exact hxy.symm
            exact (r.injective.iterate x) h1
          have hle := Nat.le_of_dvd (by omega : 0 < y - x)
            (Function.IsPeriodicPt.minimalPeriod_dvd hper_diff)
          omega
        rcases lt_trichotomy a b with hlt | heq | hgt
        · exact absurd hlt (haux a b ha_lt hb_lt hiter_eq)
        · exact heq
        · exact absurd hgt (haux b a hb_lt ha_lt hiter_eq.symm)
    have hL'_exp : L.toGCA.IsExpansive ↔ ∀ t : Fin m, cycleShift r shift t ≠ 0 := by
      rw [← L.toGCA.isExpansive_mapEquiv e, ← L.mapEquiv_toGCA e]
      exact (simpleProd_expansive_mixing_transitive_iff ‹IsSimpleGroup S› L'.toGCA hL'_inj
        r shift θ hF).1
    rw [hL'_exp]
    constructor
    · intro hall t
      rw [← hsum_eq t]
      exact hall (factorFinset e t)
        (by rw [hM_eq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _))
    · intro hall T hTmem
      rw [hM_eq, Finset.mem_image] at hTmem
      rcases hTmem with ⟨t, _, rfl⟩
      rw [hsum_eq t]
      exact hall t
  · simp only [hinj, false_and, false_iff]
    intro hexp
    exact hinj (L.toGCA.isExpansive_iff.mp hexp).1.1

end NonAbelianSoundness

theorem decideInjectiveNonAbelianIS_eq_true_iff [Nontrivial G]
    (hIS : IsInvariantlySimple G) (hnonab : ¬ ∀ a b : G, a * b = b * a)
    {ρ : ℕ} (L : LocalGCA G ρ) :
    decideInjectiveNonAbelianIS L = true ↔ Function.Injective L.toGCA := by
  obtain ⟨S, _, hS_fin, hS_simple, m, _, ⟨e⟩⟩ := invariantlySimple_equiv_pi_simple hIS
  have hS_nonab : ¬ ∀ a b : S, a * b = b * a := fun hcomm ↦ hnonab fun a b ↦
    e.injective (by rw [map_mul, map_mul]; ext i; exact hcomm (e a i) (e b i))
  exact decideInjectiveNonAbelianIS_eq_true_iff_of_equiv hS_nonab e L

theorem decideExpansiveNonAbelianIS_eq_true_iff [Nontrivial G]
    (hIS : IsInvariantlySimple G) (hnonab : ¬ ∀ a b : G, a * b = b * a)
    {ρ : ℕ} (L : LocalGCA G ρ) :
    decideExpansiveNonAbelianIS L = true ↔ L.toGCA.IsExpansive := by
  obtain ⟨S, _, hS_fin, hS_simple, m, _, ⟨e⟩⟩ := invariantlySimple_equiv_pi_simple hIS
  have hS_nonab : ¬ ∀ a b : S, a * b = b * a := fun hcomm ↦ hnonab fun a b ↦
    e.injective (by rw [map_mul, map_mul]; ext i; exact hcomm (e a i) (e b i))
  exact decideExpansiveNonAbelianIS_eq_true_iff_of_equiv hS_nonab e L

end NonAbelianDecision

/-! ### Theorem 5 decidability (`simpleiso`, `main.tex:1070`) -/

section SimpleProdDecidability

variable {S : Type*} [Group S] [Fintype S] [DecidableEq S]

/-- Computable expansivity decision procedure for a local GCA on `Fin m → S` (`S` finite
non-abelian simple) (**Theorem 5**, `simpleiso`, `main.tex:1070`). -/
def decideExpansiveSimpleProd {m ρ : ℕ} (L : LocalGCA (Fin m → S) ρ) : Bool :=
  decideExpansiveNonAbelianIS L

theorem decideExpansiveSimpleProd_eq_true_iff {m ρ : ℕ}
    (hsimple : IsSimpleGroup S)
    (hnonab : ¬ ∀ a b : S, a * b = b * a) (L : LocalGCA (Fin m → S) ρ) :
    decideExpansiveSimpleProd L = true ↔ L.toGCA.IsExpansive := by
  let _ : IsSimpleGroup S := hsimple
  exact decideExpansiveNonAbelianIS_eq_true_iff_of_equiv hnonab (MulEquiv.refl _) L

/-- Computable `Decidable` instance for expansivity on `Fin m → S` (**Theorem 5**,
`main.tex:1070`). -/
def decidableIsExpansiveSimpleProd {m ρ : ℕ} (hsimple : IsSimpleGroup S)
    (hnonab : ¬ ∀ a b : S, a * b = b * a)
    (L : LocalGCA (Fin m → S) ρ) : Decidable L.toGCA.IsExpansive :=
  decidable_of_iff (decideExpansiveSimpleProd L = true)
    (decideExpansiveSimpleProd_eq_true_iff hsimple hnonab L)

/-- Computable `Decidable` instance for topological transitivity of an injective GCA on
`Fin m → S` (**Theorem 5**, `simpleiso`, `main.tex:1070`). -/
def decidableIsTopologicallyTransitiveSimpleProd {m ρ : ℕ}
    (hsimple : IsSimpleGroup S)
    (hnonab : ¬ ∀ a b : S, a * b = b * a) (L : LocalGCA (Fin m → S) ρ)
    (hinj : Function.Injective L.toGCA) : Decidable L.toGCA.IsTopologicallyTransitive :=
  decidable_of_iff (decideExpansiveSimpleProd L = true)
    ((decideExpansiveSimpleProd_eq_true_iff hsimple hnonab L).trans
      (isTopologicallyTransitive_iff_isExpansive_of_nonabelian_simple_prod
        hsimple hnonab L.toGCA hinj).symm)

end SimpleProdDecidability

/-! ### Theorem 7 (`main2`, `main.tex:1156`) and Corollary 1 (`main.tex:926`) -/

private theorem card_cosetGroup_lt_of_proper {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {S : Finset G} (hS : IsProperFullyInvariantFinset S) :
    Fintype.card (CosetGroup (finsetToSubgroup S hS.one_mem hS.mul_mem hS.inv_mem)) <
      Fintype.card G := by
  let _ : (finsetToSubgroup S hS.one_mem hS.mul_mem hS.inv_mem).Normal :=
    normal_finsetToSubgroup hS
  have hmul := card_cosetGroup_mul (finsetToSubgroup S hS.one_mem hS.mul_mem hS.inv_mem)
  have hH_gt1 : 1 < Fintype.card (finsetToSubgroup S hS.one_mem hS.mul_mem hS.inv_mem) := by
    rw [card_finsetToSubgroup]; exact hS.one_lt_card
  have hQ_pos :
      0 < Fintype.card (CosetGroup (finsetToSubgroup S hS.one_mem hS.mul_mem hS.inv_mem)) :=
    Fintype.card_pos_iff.mpr ⟨1⟩
  nlinarith

/-- **Computable Injectivity Decision Procedure** on any finite group `G`. -/
def decideInjective.{u} {G : Type u} [Group G] [Fintype G] [DecidableEq G] {ρ : ℕ}
    (L : LocalGCA G ρ) : Bool :=
  let FIs := properFullyInvariantFinsets G
  if _h : FIs.Nonempty then
    decide (∀ S ∈ FIs.attach,
      let hS : IsProperFullyInvariantFinset S.1 := (mem_properFullyInvariantFinsets S.1).mp S.2
      let H := finsetToSubgroup S.1 hS.one_mem hS.mul_mem hS.inv_mem
      let _ : H.Normal := normal_finsetToSubgroup hS
      let hinv : L.toGCA.PreservesSubgroup H :=
        L.toGCA.preservesSubgroup_of_isFullyInvariant (isFullyInvariant_finsetToSubgroup hS)
      decideInjective (L.quotientCoset H hinv) = true ∧
      decideInjective (L.restrict H hinv) = true)
  else if Fintype.card G ≤ 1 then
    true
  else if decide (∀ a b : G, a * b = b * a) then
    decideInjectiveAbelianIS L
  else
    decideInjectiveNonAbelianIS L
termination_by Fintype.card G
decreasing_by
  all_goals first
    | exact card_cosetGroup_lt_of_proper
        ((mem_properFullyInvariantFinsets _).mp (Subtype.property _))
    | (rw [card_finsetToSubgroup]
       exact ((mem_properFullyInvariantFinsets _).mp (Subtype.property _)).card_lt)

/-- **Theorem 7 (`main2`, `main.tex:1156`) — Computable Expansivity Decision Procedure**:
decides `L.toGCA.IsExpansive` for any local GCA `L` on any finite group `G` (100% computable,
zero `Classical.choice`, zero extra ordering assumptions). -/
def decideExpansive.{u} {G : Type u} [Group G] [Fintype G] [DecidableEq G] {ρ : ℕ}
    (L : LocalGCA G ρ) : Bool :=
  let FIs := properFullyInvariantFinsets G
  if _h : FIs.Nonempty then
    decide (∀ S ∈ FIs.attach,
      let hS : IsProperFullyInvariantFinset S.1 := (mem_properFullyInvariantFinsets S.1).mp S.2
      let H := finsetToSubgroup S.1 hS.one_mem hS.mul_mem hS.inv_mem
      let _ : H.Normal := normal_finsetToSubgroup hS
      let hinv : L.toGCA.PreservesSubgroup H :=
        L.toGCA.preservesSubgroup_of_isFullyInvariant (isFullyInvariant_finsetToSubgroup hS)
      decideExpansive (L.quotientCoset H hinv) = true ∧
      decideExpansive (L.restrict H hinv) = true)
  else if Fintype.card G ≤ 1 then
    true
  else if decide (∀ a b : G, a * b = b * a) then
    decideExpansiveAbelianIS L
  else
    decideExpansiveNonAbelianIS L
termination_by Fintype.card G
decreasing_by
  all_goals first
    | exact card_cosetGroup_lt_of_proper
        ((mem_properFullyInvariantFinsets _).mp (Subtype.property _))
    | (rw [card_finsetToSubgroup]
       exact ((mem_properFullyInvariantFinsets _).mp (Subtype.property _)).card_lt)

private theorem decideInjective_aux.{u} :
    ∀ (N : ℕ) {G : Type u} [Group G] [Fintype G] [DecidableEq G],
      Fintype.card G = N → ∀ {ρ : ℕ} (L : LocalGCA G ρ),
        decideInjective L = true ↔ Function.Injective L.toGCA := by
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro G _ _ _ hcard ρ L
    rw [decideInjective]
    dsimp only
    split_ifs with hne hle1 hab
    · rw [decide_eq_true_iff]
      have hstep : ∀ S : { x // x ∈ properFullyInvariantFinsets G },
          let hS : IsProperFullyInvariantFinset S.1 := (mem_properFullyInvariantFinsets S.1).mp S.2
          let H := finsetToSubgroup S.1 hS.one_mem hS.mul_mem hS.inv_mem
          let _ : H.Normal := normal_finsetToSubgroup hS
          let hinv : L.toGCA.PreservesSubgroup H :=
            L.toGCA.preservesSubgroup_of_isFullyInvariant (isFullyInvariant_finsetToSubgroup hS)
          (decideInjective (L.quotientCoset H hinv) = true ∧
            decideInjective (L.restrict H hinv) = true) ↔ Function.Injective L.toGCA := by
        intro S
        dsimp only
        let hS : IsProperFullyInvariantFinset S.1 := (mem_properFullyInvariantFinsets S.1).mp S.2
        let H := finsetToSubgroup S.1 hS.one_mem hS.mul_mem hS.inv_mem
        have hnorm : H.Normal := normal_finsetToSubgroup hS
        have hinv : L.toGCA.PreservesSubgroup H :=
          L.toGCA.preservesSubgroup_of_isFullyInvariant (isFullyInvariant_finsetToSubgroup hS)
        have hH_lt : Fintype.card H < N := by
          rw [← hcard, card_finsetToSubgroup]; exact hS.card_lt
        have hQ_lt : Fintype.card (CosetGroup H) < N := by
          rw [← hcard]
          have hmul := card_cosetGroup_mul H
          have hH_gt1 : 1 < Fintype.card H := by rw [card_finsetToSubgroup]; exact hS.one_lt_card
          have hQ_pos : 0 < Fintype.card (CosetGroup H) := Fintype.card_pos_iff.mpr ⟨1⟩
          nlinarith
        rw [ih (Fintype.card (CosetGroup H)) hQ_lt rfl (L.quotientCoset H hinv),
          ih (Fintype.card H) hH_lt rfl (L.restrict H hinv),
          LocalGCA.quotientCoset_toGCA, GCA.mapEquiv_injective_iff,
          LocalGCA.restrict_toGCA, and_comm, ← L.toGCA.injective_iff_restrict_and_quotient H hinv]
      constructor
      · intro hall
        obtain ⟨S₀, hS₀⟩ := hne
        exact (hstep ⟨S₀, hS₀⟩).mp (hall ⟨S₀, hS₀⟩ (Finset.mem_attach _ _))
      · intro hinj S _
        exact (hstep S).mpr hinj
    · have hsub : Subsingleton G := Fintype.card_le_one_iff_subsingleton.mp hle1
      simp only [true_iff]
      intro c₁ c₂ _
      exact funext fun _ ↦ Subsingleton.elim _ _
    · have hIS : IsInvariantlySimple G :=
        properFullyInvariantFinsets_eq_empty_iff.mp (Finset.not_nonempty_iff_eq_empty.mp hne)
      have hnt : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      exact decideInjectiveAbelianIS_eq_true_iff hIS (decide_eq_true_eq.mp hab) L
    · have hIS : IsInvariantlySimple G :=
        properFullyInvariantFinsets_eq_empty_iff.mp (Finset.not_nonempty_iff_eq_empty.mp hne)
      have hnt : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      have hnonab : ¬ ∀ a b : G, a * b = b * a := fun h ↦ hab (decide_eq_true_eq.mpr h)
      exact decideInjectiveNonAbelianIS_eq_true_iff hIS hnonab L

/-- Soundness and completeness of `decideInjective`. -/
theorem decideInjective_eq_true_iff.{u} {G : Type u} [Group G] [Fintype G] [DecidableEq G]
    {ρ : ℕ} (L : LocalGCA G ρ) :
    decideInjective L = true ↔ Function.Injective L.toGCA :=
  decideInjective_aux (Fintype.card G) rfl L

/-- Computable `Decidable` instance for `Function.Injective L.toGCA`. -/
def decidableInjective.{u} {G : Type u} [Group G] [Fintype G] [DecidableEq G]
    {ρ : ℕ} (L : LocalGCA G ρ) : Decidable (Function.Injective L.toGCA) :=
  decidable_of_iff (decideInjective L = true) (decideInjective_eq_true_iff L)

private theorem decideExpansive_aux.{u} :
    ∀ (N : ℕ) {G : Type u} [Group G] [Fintype G] [DecidableEq G],
      Fintype.card G = N → ∀ {ρ : ℕ} (L : LocalGCA G ρ),
        decideExpansive L = true ↔ L.toGCA.IsExpansive := by
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro G _ _ _ hcard ρ L
    rw [decideExpansive]
    dsimp only
    split_ifs with hne hle1 hab
    · rw [decide_eq_true_iff]
      have hstep : ∀ S : { x // x ∈ properFullyInvariantFinsets G },
          let hS : IsProperFullyInvariantFinset S.1 := (mem_properFullyInvariantFinsets S.1).mp S.2
          let H := finsetToSubgroup S.1 hS.one_mem hS.mul_mem hS.inv_mem
          let _ : H.Normal := normal_finsetToSubgroup hS
          let hinv : L.toGCA.PreservesSubgroup H :=
            L.toGCA.preservesSubgroup_of_isFullyInvariant (isFullyInvariant_finsetToSubgroup hS)
          (decideExpansive (L.quotientCoset H hinv) = true ∧
            decideExpansive (L.restrict H hinv) = true) ↔ L.toGCA.IsExpansive := by
        intro S
        dsimp only
        let hS : IsProperFullyInvariantFinset S.1 := (mem_properFullyInvariantFinsets S.1).mp S.2
        let H := finsetToSubgroup S.1 hS.one_mem hS.mul_mem hS.inv_mem
        have hnorm : H.Normal := normal_finsetToSubgroup hS
        have hinv : L.toGCA.PreservesSubgroup H :=
          L.toGCA.preservesSubgroup_of_isFullyInvariant (isFullyInvariant_finsetToSubgroup hS)
        have hH_lt : Fintype.card H < N := by
          rw [← hcard, card_finsetToSubgroup]; exact hS.card_lt
        have hQ_lt : Fintype.card (CosetGroup H) < N := by
          rw [← hcard]
          have hmul := card_cosetGroup_mul H
          have hH_gt1 : 1 < Fintype.card H := by rw [card_finsetToSubgroup]; exact hS.one_lt_card
          have hQ_pos : 0 < Fintype.card (CosetGroup H) := Fintype.card_pos_iff.mpr ⟨1⟩
          nlinarith
        rw [ih (Fintype.card (CosetGroup H)) hQ_lt rfl (L.quotientCoset H hinv),
          ih (Fintype.card H) hH_lt rfl (L.restrict H hinv),
          LocalGCA.quotientCoset_toGCA, GCA.isExpansive_mapEquiv, LocalGCA.restrict_toGCA]
        constructor
        · rintro ⟨hQ, hH⟩
          have hQi : Function.Injective (L.toGCA.quotient H hinv) :=
            ((L.toGCA.quotient H hinv).isExpansive_iff.mp hQ).1.1
          have hHi : Function.Injective (L.toGCA.restrict H hinv) :=
            ((L.toGCA.restrict H hinv).isExpansive_iff.mp hH).1.1
          have hinj := (L.toGCA.injective_iff_restrict_and_quotient H hinv).mpr ⟨hHi, hQi⟩
          exact (L.toGCA.isExpansive_iff_restrict_and_quotient hinj H hinv).mpr ⟨hH, hQ⟩
        · intro hexp
          have hinj : Function.Injective L.toGCA := (L.toGCA.isExpansive_iff.mp hexp).1.1
          have hboth := (L.toGCA.isExpansive_iff_restrict_and_quotient hinj H hinv).mp hexp
          exact ⟨hboth.2, hboth.1⟩
      constructor
      · intro hall
        obtain ⟨S₀, hS₀⟩ := hne
        exact (hstep ⟨S₀, hS₀⟩).mp (hall ⟨S₀, hS₀⟩ (Finset.mem_attach _ _))
      · intro hexp S _
        exact (hstep S).mpr hexp
    · have hsub : Subsingleton G := Fintype.card_le_one_iff_subsingleton.mp hle1
      simp only [true_iff]
      have hinj : Function.Injective L.toGCA := fun _ _ _ ↦ funext fun _ ↦ Subsingleton.elim _ _
      rw [L.toGCA.isExpansive_iff_exists_window_zpow hinj]
      exact ⟨0, fun _ _ ↦ funext fun _ ↦ Subsingleton.elim _ _⟩
    · have hIS : IsInvariantlySimple G :=
        properFullyInvariantFinsets_eq_empty_iff.mp (Finset.not_nonempty_iff_eq_empty.mp hne)
      have hnt : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      exact decideExpansiveAbelianIS_eq_true_iff hIS (decide_eq_true_eq.mp hab) L
    · have hIS : IsInvariantlySimple G :=
        properFullyInvariantFinsets_eq_empty_iff.mp (Finset.not_nonempty_iff_eq_empty.mp hne)
      have hnt : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      have hnonab : ¬ ∀ a b : G, a * b = b * a := fun h ↦ hab (decide_eq_true_eq.mpr h)
      exact decideExpansiveNonAbelianIS_eq_true_iff hIS hnonab L

/-- **Theorem 7** (`main.tex:1156`, `main2`): `decideExpansive L = true` if and only if `L.toGCA`
is expansive. -/
theorem decideExpansive_eq_true_iff.{u} {G : Type u} [Group G] [Fintype G] [DecidableEq G]
    {ρ : ℕ} (L : LocalGCA G ρ) :
    decideExpansive L = true ↔ L.toGCA.IsExpansive :=
  decideExpansive_aux (Fintype.card G) rfl L

/-- **Theorem 7** (`main.tex:1156`, `main2`): expansivity is computably decidable for every local
GCA on every finite group `G`. -/
def decidableIsExpansive.{u} {G : Type u} [Group G] [Fintype G] [DecidableEq G]
    {ρ : ℕ} (L : LocalGCA G ρ) : Decidable L.toGCA.IsExpansive :=
  decidable_of_iff (decideExpansive L = true) (decideExpansive_eq_true_iff L)

/-- **Corollary 1** (`main.tex:926`): computable expansivity decision procedure for GCAs on finite
abelian groups. -/
def decideExpansiveAbelian.{u} {G : Type u} [CommGroup G] [Fintype G] [DecidableEq G]
    {ρ : ℕ} (L : LocalGCA G ρ) : Bool :=
  decideExpansive L

theorem decideExpansiveAbelian_eq_true_iff.{u} {G : Type u} [CommGroup G] [Fintype G]
    [DecidableEq G] {ρ : ℕ} (L : LocalGCA G ρ) :
    decideExpansiveAbelian L = true ↔ L.toGCA.IsExpansive :=
  decideExpansive_eq_true_iff L

/-- **Corollary 1** (`main.tex:926`): expansivity is computably decidable for every local GCA on
every finite abelian group. -/
def decidableIsExpansiveAbelian.{u} {G : Type u} [CommGroup G] [Fintype G] [DecidableEq G]
    {ρ : ℕ} (L : LocalGCA G ρ) : Decidable L.toGCA.IsExpansive :=
  decidableIsExpansive L

/-! ### Non-degenerate non-vacuity witnesses across all four group classes -/

/-- Radius-1 left shift `LocalGCA G 1` (`c ↦ shiftMap c`) on any group `G`. -/
def leftShiftLocalGCA (G : Type*) [Group G] : LocalGCA G 1 where
  localRule :=
    { toFun := fun w ↦ w ⟨2, by omega⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }

theorem leftShiftLocalGCA_toGCA (G : Type*) [Group G] (c : ℤ → G) (z : ℤ) :
    (leftShiftLocalGCA G).toGCA c z = c (z + 1) := by
  rw [LocalGCA.toGCA_apply]
  change LocalGCA.window 1 c z ⟨2, by omega⟩ = c (z + 1)
  rw [LocalGCA.window_apply]
  congr 1

theorem leftShiftLocalGCA_injective (G : Type*) [Group G] :
    Function.Injective (leftShiftLocalGCA G).toGCA := by
  intro c₁ c₂ heq
  ext z
  have h := congrFun heq (z - 1)
  rw [leftShiftLocalGCA_toGCA, leftShiftLocalGCA_toGCA] at h
  simpa using h

theorem leftShiftLocalGCA_isExpansive (G : Type*) [Group G] [Finite G] :
    (leftShiftLocalGCA G).toGCA.IsExpansive := by
  have hinj := leftShiftLocalGCA_injective G
  rw [(leftShiftLocalGCA G).toGCA.isExpansive_iff_exists_window_zpow hinj]
  refine ⟨0, fun c hc ↦ ?_⟩
  have hzpow : ∀ (n : ℤ) (x : ℤ → G) (j : ℤ),
      (leftShiftLocalGCA G).toGCA.zpow hinj n x j = x (j + n) := by
    have hnat : ∀ (k : ℕ) (x : ℤ → G) (j : ℤ),
        (leftShiftLocalGCA G).toGCA.zpow hinj (k : ℤ) x j = x (j + (k : ℤ)) := by
      intro k
      induction k with
      | zero => intro x j; simp
      | succ k ih =>
        intro x j
        have harg : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; omega
        rw [harg, GCA.zpow_add, GCA.zpow_one, ih, leftShiftLocalGCA_toGCA]
        congr 1; omega
    intro n x j
    cases n with
    | ofNat k => exact hnat k x j
    | negSucc k =>
      let y := (leftShiftLocalGCA G).toGCA.zpow hinj (Int.negSucc k) x
      have h1 : (leftShiftLocalGCA G).toGCA.zpow hinj ((k + 1 : ℕ) : ℤ) y = x := by
        dsimp only [y]
        rw [← GCA.zpow_add]
        have h0 : ((k + 1 : ℕ) : ℤ) + Int.negSucc k = 0 := by omega
        rw [h0, GCA.zpow_zero, GCA.id_apply]
      have h2 := congrFun h1 (j + Int.negSucc k)
      rw [hnat (k + 1) y] at h2
      have harg : j + Int.negSucc k + ((k + 1 : ℕ) : ℤ) = j := by omega
      rwa [harg] at h2
  ext z
  have h := hc z 0 (by simp)
  rw [hzpow z c 0, zero_add] at h
  exact h

/-- Witness 1 (non-abelian simple group `A_5`): `alternatingGroup (Fin 5)` is finite, simple,
and non-abelian, and the left shift on `Fin 2 → alternatingGroup (Fin 5)` is injective, expansive,
topologically mixing, and topologically transitive. -/
theorem witness_alternating5_simple_nonabelian :
    IsSimpleGroup (alternatingGroup (Fin 5)) ∧
    (¬ ∀ a b : alternatingGroup (Fin 5), a * b = b * a) ∧
    (leftShiftLocalGCA (Fin 2 → alternatingGroup (Fin 5))).toGCA.IsExpansive ∧
    (leftShiftLocalGCA (Fin 2 → alternatingGroup (Fin 5))).toGCA.IsTopologicallyMixing := by
  have hsimple : IsSimpleGroup (alternatingGroup (Fin 5)) :=
    alternatingGroup.isSimpleGroup (by simp)
  have hnonab : ¬ ∀ a b : alternatingGroup (Fin 5), a * b = b * a := by
    intro hcomm
    let σ : Equiv.Perm (Fin 5) := Equiv.swap 0 1 * Equiv.swap 1 2
    let τ : Equiv.Perm (Fin 5) := Equiv.swap 1 2 * Equiv.swap 2 3
    have hσ : σ ∈ alternatingGroup (Fin 5) := by
      rw [Equiv.Perm.mem_alternatingGroup]; decide
    have hτ : τ ∈ alternatingGroup (Fin 5) := by
      rw [Equiv.Perm.mem_alternatingGroup]; decide
    have heq : σ * τ = τ * σ := congrArg Subtype.val (hcomm ⟨σ, hσ⟩ ⟨τ, hτ⟩)
    exact absurd heq (by decide)
  have hexp := leftShiftLocalGCA_isExpansive (Fin 2 → alternatingGroup (Fin 5))
  exact ⟨hsimple, hnonab, hexp,
    (leftShiftLocalGCA _).toGCA.isTopologicallyMixing_of_isExpansive hexp⟩

/-- Witness 2 (non-invariantly-simple non-abelian group `S_3 = Equiv.Perm (Fin 3)`): `A_3` is a
proper nontrivial fully invariant subgroup of `S_3`, and the left shift on `S_3` is expansive and
topologically mixing. -/
theorem witness_perm3_not_invariantlySimple :
    ¬ IsInvariantlySimple (Equiv.Perm (Fin 3)) ∧
    (leftShiftLocalGCA (Equiv.Perm (Fin 3))).toGCA.IsExpansive ∧
    (leftShiftLocalGCA (Equiv.Perm (Fin 3))).toGCA.IsTopologicallyMixing := by
  have hnotIS : ¬ IsInvariantlySimple (Equiv.Perm (Fin 3)) := by
    intro hIS
    have hfi : IsFullyInvariant (alternatingGroup (Fin 3)) := by
      rw [isFullyInvariant_iff]
      intro φ g hg
      have hord3 : g ^ 3 = 1 := by
        rw [Equiv.Perm.mem_alternatingGroup] at hg
        revert g hg
        decide
      have hφ3 : (φ g) ^ 3 = 1 := by rw [← map_pow, hord3, map_one]
      have hall3 : ∀ x : Equiv.Perm (Fin 3), x ^ 3 = 1 → Equiv.Perm.sign x = 1 := by
        decide
      exact Equiv.Perm.mem_alternatingGroup.mpr (hall3 (φ g) hφ3)
    rcases (isInvariantlySimple_iff.mp hIS) (alternatingGroup (Fin 3)) hfi with hbot | htop
    · have hmem : (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) ∈ alternatingGroup (Fin 3) := by
        rw [Equiv.Perm.mem_alternatingGroup]; decide
      rw [hbot, Subgroup.mem_bot] at hmem
      exact absurd hmem (by decide)
    · have hmem : Equiv.swap (0 : Fin 3) 1 ∈ alternatingGroup (Fin 3) := by rw [htop]; trivial
      rw [Equiv.Perm.mem_alternatingGroup] at hmem
      exact absurd hmem (by decide)
  have hexp := leftShiftLocalGCA_isExpansive (Equiv.Perm (Fin 3))
  exact ⟨hnotIS, hexp, (leftShiftLocalGCA _).toGCA.isTopologicallyMixing_of_isExpansive hexp⟩

/-- Witness 3 (computable decision procedure agrees with truth on concrete `(ℤ/2ℤ)^2` shift). -/
theorem witness_decideExpansive_zmod2 :
    decideExpansive (leftShiftLocalGCA (Fin 2 → Multiplicative (ZMod 2))) = true :=
  (decideExpansive_eq_true_iff _).mpr
    (leftShiftLocalGCA_isExpansive (Fin 2 → Multiplicative (ZMod 2)))

end Papers.arxiv_2510_14568
