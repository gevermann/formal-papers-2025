module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Bishop, Eduard Schesler, "A branch
   group with unsolvable conjugacy problem", arXiv:2509.12161, https://arxiv.org/abs/2509.12161v2.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_12161.TildeAut
public import PaperLib.GroupTheory.GroupAction.RootedTree.SphericallyHomogeneous.HomogeneousBridge
public import PaperLib.GroupTheory.GroupAction.RootedTree.SphericallyHomogeneous.Boundary
public import PaperLib.GroupTheory.Perm.AlternatingClosure

import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.GroupTheory.Commutator.Basic

/-!
# Branch Structure, Wreath Decomposition, and Germ Embedding of $\Gamma_\ell$

Formalizes Section 4.2 of Alex Bishop and Eduard Schesler,
*A branch group with unsolvable conjugacy problem* (`arXiv:2509.12161v2`): alternating generation
(`altLetter6_commutator_top`, `alternating_eq_closure_conj_paper`), the commutator trick for rigid
vertex lifts (`vertexLift_mem_Gamma`), finite generation (`fg_Gamma`), level transitivity and
branch subgroup/group properties (`actsTransitivelyOnLevel_Gamma`, `isLevelTransitive_Gamma`,
`levelStabilizer_Gamma_le_rigidLevelStabilizer`, `levelStabilizer_Gamma_eq_rigidLevelStabilizer`,
`isBranchSubgroup_Gamma`, `isBranchGroup_Gamma`), wreath decomposition (`gammaWreathAct`,
`gammaWreathEquiv`), and germ injectivity (`omegaRay`, `germHom`, `germHom_injective`).
All results are proved under standard Lean axioms.

## Source correspondence

- `arxiv_v2.tex` (`arXiv:2509.12161v2`), Section 4.2:
  - Lemma `\label{lem:alternating}`: `alternating_eq_closure_conj_paper`
  - Lemma `\label{lem:branch-group-arg}`: `fg_Gamma`, `isBranchSubgroup_Gamma`,
    `levelStabilizer_Gamma_eq_rigidLevelStabilizer`, `isBranchGroup_Gamma`, `gammaWreathEquiv`
  - Definition `\label{def:germ}` and Lemma `\label{lem:embedding-into-germ}`: `omegaRay`,
    `germHom`, `germHom_injective` via `MulAction.Germ`

## Formalization Notes

None.
-/

namespace Papers.arxiv_2509_12161

public section

open PaperLib
open scoped SeqTreeWord commutatorElement MulAction.Germ

/-! ### 1. Alternating Generation and Simplicity of $\mathrm{Alt}(6)$ -/

/-- The alternating group `AltLetter6` $\cong \mathrm{Alt}(6)$ is perfect: $[A, A] = A$. -/
theorem altLetter6_commutator_top :
    (⁅(⊤ : Subgroup AltLetter6), ⊤⁆ : Subgroup AltLetter6) = ⊤ := by
  have : IsSimpleGroup AltLetter6 := alternatingGroup.isSimpleGroup
    (by rw [Nat.card_eq_fintype_card, card_letter6]; decide)
  rcases Subgroup.Normal.eq_bot_or_eq_top
      (⁅(⊤ : Subgroup AltLetter6), ⊤⁆ : Subgroup AltLetter6) with hbot | htop
  · exfalso
    let a : AltLetter6 := ⟨Equiv.swap .x .y * Equiv.swap .x .z,
      Equiv.Perm.mul_mem_alternatingGroup_of_isSwap
        ⟨.x, .y, by decide, rfl⟩ ⟨.x, .z, by decide, rfl⟩⟩
    let b : AltLetter6 := ⟨Equiv.swap .x .o * Equiv.swap .x .p,
      Equiv.Perm.mul_mem_alternatingGroup_of_isSwap
        ⟨.x, .o, by decide, rfl⟩ ⟨.x, .p, by decide, rfl⟩⟩
    have hmem := Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)
    rw [hbot, Subgroup.mem_bot] at hmem
    have hval := congrArg (fun σ : AltLetter6 ↦ (σ : Equiv.Perm Letter6) .x)
      (commutatorElement_eq_one_iff_mul_comm.mp hmem)
    simp [a, b, Equiv.swap_apply_def] at hval
  · exact htop

/-- Let $\Omega$ be a finite set with $A, B \subseteq \Omega$ satisfying $\Omega = A \cup B$ and
$A \cap B = \{\omega\}$ (whence $|A| \ge 3$ by
`alternatingGroup.three_le_card_of_inter_singleton`). If $G \le \mathrm{Alt}(\Omega)$ fixes two
distinct elements of $A \setminus \{\omega\}$ and acts transitively on $B$, then the
$G$-conjugates of $\mathrm{Alt}(A)$ generate $\mathrm{Alt}(\Omega)$. -/
theorem alternating_eq_closure_conj_paper {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {A : Finset Ω} {B : Set Ω} {ω : Ω} {G : Subgroup (alternatingGroup Ω)}
    (hAB_union : (A : Set Ω) ∪ B = Set.univ) (hAB_inter : (A : Set Ω) ∩ B = {ω})
    (hfix : ∃ p ∈ (A : Set Ω) \ {ω}, ∃ q ∈ (A : Set Ω) \ {ω},
      p ≠ q ∧ ∀ g ∈ G, (g : Equiv.Perm Ω) p = p ∧ (g : Equiv.Perm Ω) q = q)
    (htrans : ∀ x ∈ B, ∀ y ∈ B, ∃ g ∈ G, (g : Equiv.Perm Ω) x = y) :
    Subgroup.closure {h : alternatingGroup Ω |
      ∃ g ∈ G, ∃ k ∈ (alternatingGroup.ofSubtype A).range, h = g * k * g⁻¹} = ⊤ :=
  alternatingGroup.alternating_eq_closure_conj hAB_union hAB_inter hfix htrans

/-! ### 2. Commutator Trick and Rigid Vertex Lifts into $\Gamma_\ell$ -/

private lemma bAut_eq_rootedAut {G : Type*} [Group G] (N : ResidualChain G) (ℓ : ℕ)
    (σ : alternatingGroup (Alphabet N ℓ)) :
    bAut N ℓ σ = SeqTreeAut.rootedAut (σ : Equiv.Perm (Alphabet N ℓ)) :=
  eq_of_firstLevelPerm_eq_of_sectionAt_eq N ℓ
    (by rw [firstLevelPerm_bAut, SeqTreeAut.firstLevelPerm_rootedAut])
    fun d ↦ by rw [sectionAt_bAut, sectionAt_rootedAut]

private lemma exists_alt_apply_eq {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (hcard : 3 ≤ Fintype.card Ω) (a b : Ω) :
    ∃ σ : alternatingGroup Ω, (σ : Equiv.Perm Ω) a = b := by
  by_cases hab : a = b
  · exact ⟨1, by simp [hab]⟩
  · have hpos : 0 < ((Finset.univ.erase a).erase b).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hab, Finset.mem_univ b⟩),
        Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]; omega
    obtain ⟨c, hc⟩ := Finset.card_pos.mp hpos
    refine ⟨⟨Equiv.swap a c * Equiv.swap a b, Equiv.Perm.mul_mem_alternatingGroup_of_isSwap
      ⟨a, c, (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1.symm, rfl⟩
      ⟨a, b, hab, rfl⟩⟩, ?_⟩
    change Equiv.swap a c (Equiv.swap a b a) = b
    rw [Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne (Ne.symm hab) (Ne.symm (Finset.mem_erase.mp hc).1)]

private lemma sectionAt_conj_bAut {G : Type*} [Group G] (N : ResidualChain G) (ℓ : ℕ)
    (σ : alternatingGroup (Alphabet N ℓ))
    (γ : SeqTreeAut (SeqTreeShift (Alphabet N) ℓ)) (d : Alphabet N ℓ) :
    sectionAt N ℓ ((bAut N ℓ σ)⁻¹ * γ * bAut N ℓ σ) d =
      sectionAt N ℓ γ ((σ : Equiv.Perm (Alphabet N ℓ)) d) := by
  rw [← map_inv (bAut N ℓ), sectionAt_mul, sectionAt_mul, firstLevelPerm_bAut,
    sectionAt_bAut, one_mul, sectionAt_bAut, mul_one]

private lemma vertexLift_mem_Gamma_of_mem {G : Type*} [Group G] (N : ResidualChain G) (ℓ : ℕ)
    {a b : Alphabet N ℓ} {γ : SeqTreeAut (SeqTreeShift (Alphabet N) (ℓ + 1))}
    (hγ : vertexLift N ℓ a γ ∈ Gamma N ℓ) : vertexLift N ℓ b γ ∈ Gamma N ℓ := by
  classical
  obtain ⟨σ, hσ⟩ := exists_alt_apply_eq (by have := card_alphabet_ge_six N ℓ; omega) a b
  have h1 := (Gamma N ℓ).mul_mem ((Gamma N ℓ).mul_mem (bAut_mem_Gamma N ℓ σ) hγ)
    ((Gamma N ℓ).inv_mem (bAut_mem_Gamma N ℓ σ))
  rwa [bAut_eq_rootedAut, conj_vertexLift_rootedAut, hσ] at h1

/-- Commutator trick at level $\ell$: conjugating $\widetilde{h}^{[\ell]}$ by an even permutation
swapping $\{x, y\}$ with $\{p, q\}$ and taking the commutator with $\widetilde{k}^{[\ell]}$
isolates $z_{\ell+1} \widehat{\psi_{\ell+2}([h_2, k_2])}$ inside $\Gamma_\ell$. -/
theorem vertexLift_bAut_psiAction_mem_Gamma {G : Type*} [Group G] (N : ResidualChain G) (ℓ : ℕ)
    (h k : HGroup G) :
    vertexLift N ℓ (Sum.inr .z) (bAut N (ℓ + 1) (psiAction N (ℓ + 1) ⁅h.2, k.2⁆)) ∈
      Gamma N ℓ := by
  classical
  let s₁ : Equiv.Perm (Alphabet N ℓ) := Equiv.swap (Sum.inr Extra5.x) (Sum.inr Extra5.p)
  let s₂ : Equiv.Perm (Alphabet N ℓ) := Equiv.swap (Sum.inr Extra5.y) (Sum.inr Extra5.q)
  let σ : alternatingGroup (Alphabet N ℓ) := ⟨s₁ * s₂,
    Equiv.Perm.mul_mem_alternatingGroup_of_isSwap
      ⟨Sum.inr .x, Sum.inr .p, by simp, rfl⟩ ⟨Sum.inr .y, Sum.inr .q, by simp, rfl⟩⟩
  let u := (bAut N ℓ σ)⁻¹ * tildeAut N ℓ h * bAut N ℓ σ
  have hu_perm : u.firstLevelPerm = 1 := by
    simp [u, SeqTreeAut.firstLevelPerm_mul, SeqTreeAut.firstLevelPerm_inv]
  have hk_perm : (tildeAut N ℓ k).firstLevelPerm = 1 := firstLevelPerm_tildeAut N ℓ k
  have hu_mem : u ∈ Gamma N ℓ := (Gamma N ℓ).mul_mem ((Gamma N ℓ).mul_mem
    ((Gamma N ℓ).inv_mem (bAut_mem_Gamma N ℓ σ)) (tildeAut_mem_Gamma N ℓ h)) (bAut_mem_Gamma N ℓ σ)
  have hcomm_mem : ⁅u, tildeAut N ℓ k⁆ ∈ Gamma N ℓ := by
    rw [commutatorElement_def]
    exact (Gamma N ℓ).mul_mem ((Gamma N ℓ).mul_mem ((Gamma N ℓ).mul_mem hu_mem
      (tildeAut_mem_Gamma N ℓ k)) ((Gamma N ℓ).inv_mem hu_mem))
      ((Gamma N ℓ).inv_mem (tildeAut_mem_Gamma N ℓ k))
  have hcomm_eq : ⁅u, tildeAut N ℓ k⁆ =
      vertexLift N ℓ (Sum.inr .z) (bAut N (ℓ + 1) (psiAction N (ℓ + 1) ⁅h.2, k.2⁆)) := by
    refine eq_of_firstLevelPerm_eq_of_sectionAt_eq N ℓ
      (by simp [commutatorElement_def, SeqTreeAut.firstLevelPerm_mul,
        SeqTreeAut.firstLevelPerm_inv, hu_perm, hk_perm]) fun d ↦ ?_
    rw [commutatorElement_def, sectionAt_mul, sectionAt_mul, sectionAt_mul, sectionAt_inv,
      sectionAt_inv]
    simp only [SeqTreeAut.firstLevelPerm_inv, hu_perm, hk_perm, inv_one,
      Equiv.Perm.coe_one, id_eq]
    have hσ : ∀ a : Alphabet N ℓ, (σ : Equiv.Perm (Alphabet N ℓ)) a = s₁ (s₂ a) := fun _ ↦ rfl
    by_cases hdz : d = Sum.inr .z
    · subst hdz
      have hσz : (σ : Equiv.Perm (Alphabet N ℓ)) (Sum.inr .z) = Sum.inr .z := by
        simp [hσ, s₁, s₂, Equiv.swap_apply_def]
      dsimp only [u]; rw [sectionAt_conj_bAut, hσz, sectionAt_tildeAut_z, sectionAt_tildeAut_z,
        sectionAt_vertexLift_self, ← bAut_eq_rootedAut, ← bAut_eq_rootedAut,
        ← commutatorElement_def, ← map_commutatorElement, ← map_commutatorElement]
    · rw [sectionAt_vertexLift_of_ne N ℓ hdz]; dsimp only [u]; rw [sectionAt_conj_bAut]
      rcases d with q' | (_ | _ | _ | _ | _)
      all_goals try exact absurd rfl hdz
      all_goals simp [hσ, s₁, s₂, Equiv.swap_apply_def]
  exact hcomm_eq ▸ hcomm_mem

private lemma vertexLift_z_bAut_psiAction_mem_Gamma {G : Type*} [Group G] (N : ResidualChain G)
    (ℓ : ℕ) (a : AltLetter6) :
    vertexLift N ℓ (Sum.inr .z) (bAut N (ℓ + 1) (psiAction N (ℓ + 1) a)) ∈ Gamma N ℓ := by
  let f : AltLetter6 →* SeqTreeAut (SeqTreeShift (Alphabet N) ℓ) :=
    (vertexLift N ℓ (Sum.inr .z)).comp ((bAut N (ℓ + 1)).comp (psiAction N (ℓ + 1)))
  have hle : (⁅(⊤ : Subgroup AltLetter6), ⊤⁆ : Subgroup AltLetter6) ≤ (Gamma N ℓ).comap f := by
    rw [Subgroup.commutator_le]
    exact fun a₁ _ a₂ _ ↦ vertexLift_bAut_psiAction_mem_Gamma N ℓ (1, a₁) (1, a₂)
  rw [altLetter6_commutator_top] at hle; exact hle (Subgroup.mem_top a)

private lemma vertexLift_y_bAut_mem_Gamma {G : Type*} [Group G] (N : ResidualChain G) (ℓ : ℕ)
    (τ : alternatingGroup (Alphabet N (ℓ + 1))) :
    vertexLift N ℓ (Sum.inr .y) (bAut N (ℓ + 1) τ) ∈ Gamma N ℓ := by
  have hconj_z_to_y : ∀ a : AltLetter6,
      vertexLift N ℓ (Sum.inr .y) (bAut N (ℓ + 1) (psiAction N (ℓ + 1) a)) ∈ Gamma N ℓ :=
    fun a ↦ vertexLift_mem_Gamma_of_mem N ℓ (vertexLift_z_bAut_psiAction_mem_Gamma N ℓ a)
  let K : Subgroup (alternatingGroup (Alphabet N (ℓ + 1))) :=
    (Gamma N ℓ).comap ((vertexLift N ℓ (Sum.inr .y)).comp (bAut N (ℓ + 1)))
  have hAB_union : (letter6Finset N (ℓ + 1) : Set (Alphabet N (ℓ + 1))) ∪
      Set.range (Sum.inl : Q N (ℓ + 1) → Alphabet N (ℓ + 1)) = Set.univ := by
    ext a; simp only [Set.mem_union, Set.mem_univ, iff_true, Finset.mem_coe,
      mem_letter6Finset_iff, Set.mem_range]
    rcases a with q | (_ | _ | _ | _ | _) <;> [exact Or.inr ⟨q, rfl⟩;
      exact Or.inl ⟨.x, letter6ToAlphabet_x N _⟩; exact Or.inl ⟨.y, letter6ToAlphabet_y N _⟩;
      exact Or.inl ⟨.z, letter6ToAlphabet_z N _⟩; exact Or.inl ⟨.p, letter6ToAlphabet_p N _⟩;
      exact Or.inl ⟨.q, letter6ToAlphabet_q N _⟩]
  have hAB_inter : (letter6Finset N (ℓ + 1) : Set (Alphabet N (ℓ + 1))) ∩
      Set.range (Sum.inl : Q N (ℓ + 1) → Alphabet N (ℓ + 1)) = {Sum.inl 1} := by
    ext a; simp only [Set.mem_inter_iff, Finset.mem_coe, mem_letter6Finset_iff, Set.mem_range,
      Set.mem_singleton_iff]
    refine ⟨?_, fun h ↦ h ▸ ⟨⟨.o, letter6ToAlphabet_o N _⟩, 1, rfl⟩⟩
    rintro ⟨⟨l, rfl⟩, q, hq⟩; rcases l with _ | _ | _ | _ | _ | _ <;> simp at hq ⊢
  have hfix : ∃ p ∈ (letter6Finset N (ℓ + 1) : Set (Alphabet N (ℓ + 1))) \ {Sum.inl 1},
      ∃ q ∈ (letter6Finset N (ℓ + 1) : Set (Alphabet N (ℓ + 1))) \ {Sum.inl 1},
      p ≠ q ∧ ∀ g : G, (phiAction N (ℓ + 1) g : Equiv.Perm (Alphabet N (ℓ + 1))) p = p ∧
        (phiAction N (ℓ + 1) g : Equiv.Perm (Alphabet N (ℓ + 1))) q = q :=
    ⟨Sum.inr .x, ⟨Finset.mem_coe.mpr ((mem_letter6Finset_iff N _ _).mpr ⟨.x, by simp⟩), by simp⟩,
      Sum.inr .y, ⟨Finset.mem_coe.mpr ((mem_letter6Finset_iff N _ _).mpr ⟨.y, by simp⟩), by simp⟩,
      by simp, fun g ↦ ⟨phiAction_apply_x N (ℓ + 1) g, phiAction_apply_y N (ℓ + 1) g⟩⟩
  have htrans : ∀ x ∈ Set.range (Sum.inl : Q N (ℓ + 1) → Alphabet N (ℓ + 1)),
      ∀ y ∈ Set.range (Sum.inl : Q N (ℓ + 1) → Alphabet N (ℓ + 1)),
      ∃ g : G, (phiAction N (ℓ + 1) g : Equiv.Perm (Alphabet N (ℓ + 1))) x = y := by
    rintro _ ⟨q₁, rfl⟩ _ ⟨q₂, rfl⟩; obtain ⟨g, hg⟩ := lambdaAction_transitive N (ℓ + 1) q₁ q₂
    exact ⟨g, by rw [phiAction_apply_inl, ← lambdaAction_apply, hg]⟩
  have hK_top : ⊤ ≤ K := by
    rw [← alternatingGroup.closure_conj_ofSubtype_hom_eq_top (phiAction N (ℓ + 1)) hAB_union
      hAB_inter hfix htrans, Subgroup.closure_le]
    rintro _ ⟨g, k, rfl⟩
    obtain ⟨a, ha⟩ := (psiAction_range N (ℓ + 1)).ge ⟨k, rfl⟩
    have hconj : tildeAut N ℓ (g, 1) * vertexLift N ℓ (Sum.inr .y)
        (bAut N (ℓ + 1) (alternatingGroup.ofSubtype (letter6Finset N (ℓ + 1)) k)) *
        (tildeAut N ℓ (g, 1))⁻¹ =
        vertexLift N ℓ (Sum.inr .y) (bAut N (ℓ + 1) (phiAction N (ℓ + 1) g *
          alternatingGroup.ofSubtype (letter6Finset N (ℓ + 1)) k *
          (phiAction N (ℓ + 1) g)⁻¹)) := by
      rw [conj_vertexLift_of_firstLevelPerm_one N ℓ (firstLevelPerm_tildeAut N ℓ (g, 1)),
        sectionAt_tildeAut_y, ← bAut_eq_rootedAut]; congr 1; simp only [map_mul, map_inv]
    change vertexLift N ℓ (Sum.inr .y) _ ∈ Gamma N ℓ; rw [← hconj]
    exact (Gamma N ℓ).mul_mem ((Gamma N ℓ).mul_mem (tildeAut_mem_Gamma N ℓ (g, 1))
      (ha ▸ hconj_z_to_y a)) ((Gamma N ℓ).inv_mem (tildeAut_mem_Gamma N ℓ (g, 1)))
  exact hK_top (Subgroup.mem_top τ)

private lemma vertexLift_x_tildeAut_mem_Gamma {G : Type*} [Group G] (N : ResidualChain G)
    (ℓ : ℕ) (h : HGroup G) :
    vertexLift N ℓ (Sum.inr .x) (tildeAut N (ℓ + 1) h) ∈ Gamma N ℓ := by
  let hy := vertexLift N ℓ (Sum.inr .y) (bAut N (ℓ + 1) (phiAction N (ℓ + 1) h.1))
  let hz := vertexLift N ℓ (Sum.inr .z) (bAut N (ℓ + 1) (psiAction N (ℓ + 1) h.2))
  have hprod_mem : tildeAut N ℓ h * hy⁻¹ * hz⁻¹ ∈ Gamma N ℓ :=
    (Gamma N ℓ).mul_mem ((Gamma N ℓ).mul_mem (tildeAut_mem_Gamma N ℓ h)
      ((Gamma N ℓ).inv_mem (vertexLift_y_bAut_mem_Gamma N ℓ (phiAction N (ℓ + 1) h.1))))
      ((Gamma N ℓ).inv_mem (vertexLift_z_bAut_psiAction_mem_Gamma N ℓ h.2))
  have hprod_eq : tildeAut N ℓ h * hy⁻¹ * hz⁻¹ =
      vertexLift N ℓ (Sum.inr .x) (tildeAut N (ℓ + 1) h) := by
    refine eq_of_firstLevelPerm_eq_of_sectionAt_eq N ℓ
      (by simp [hy, hz, SeqTreeAut.firstLevelPerm_mul, SeqTreeAut.firstLevelPerm_inv]) fun d ↦ ?_
    simp only [sectionAt_mul, sectionAt_inv, SeqTreeAut.firstLevelPerm_inv,
      firstLevelPerm_vertexLift, inv_one, Equiv.Perm.coe_one, id_eq, hy, hz]
    rcases d with q' | (_ | _ | _ | _ | _) <;>
      simp [sectionAt_vertexLift_of_ne, ← bAut_eq_rootedAut]
  exact hprod_eq ▸ hprod_mem

/-- Every single-letter rigid lift $d\gamma$ of an element $\gamma \in \Gamma_{\ell+1}$ at any
letter $d \in X_{\ell+1}$ lies in $\Gamma_\ell$. -/
theorem vertexLift_mem_Gamma {G : Type*} [Group G] (N : ResidualChain G) (ℓ : ℕ)
    (d : Alphabet N ℓ) {γ : SeqTreeAut (SeqTreeShift (Alphabet N) (ℓ + 1))}
    (hγ : γ ∈ Gamma N (ℓ + 1)) :
    vertexLift N ℓ d γ ∈ Gamma N ℓ := by
  have hy_all : Gamma N (ℓ + 1) ≤ (Gamma N ℓ).comap (vertexLift N ℓ (Sum.inr .y)) := by
    rw [Gamma_eq_closure, Subgroup.closure_le]
    rintro _ (⟨h, rfl⟩ | hτ)
    · exact vertexLift_mem_Gamma_of_mem N ℓ (vertexLift_x_tildeAut_mem_Gamma N ℓ h)
    · obtain ⟨σ, rfl⟩ := (mem_BSubgroup_iff N (ℓ + 1)).mp hτ
      exact vertexLift_y_bAut_mem_Gamma N ℓ σ
  exact vertexLift_mem_Gamma_of_mem N ℓ (hy_all hγ)

/-! ### 3. Finite Generation, Level Transitivity, and Branch Structure of $\Gamma_\ell$ -/

/-- When `G` is finitely generated, each subgroup `Gamma N ℓ` is finitely generated. -/
instance fg_Gamma {G : Type*} [Group G] [Group.FG G] (N : ResidualChain G) (ℓ : ℕ) :
    Group.FG (Gamma N ℓ) := by
  rw [Group.fg_iff_subgroup_fg, Gamma_eq_closure, Subgroup.closure_union,
    ← MonoidHom.coe_range, Subgroup.closure_eq, Subgroup.closure_eq]
  have hfgH : Group.FG (HGroup G) := by
    rw [Group.fg_def, ← show (⊤ : Subgroup G).prod (⊤ : Subgroup AltLetter6) = ⊤ by
      ext ⟨a, b⟩; simp]
    exact Subgroup.FG.prod (Group.fg_def.mp ‹Group.FG G›)
      (Group.fg_def.mp (Group.fg_iff_monoid_fg.mpr Monoid.fg_of_finite))
  exact ((Group.fg_iff_subgroup_fg _).mp (Group.fg_of_surjective
    (tildeAut N ℓ).rangeRestrict_surjective)).sup
    ((Group.fg_iff_subgroup_fg _).mp (Group.fg_iff_monoid_fg.mpr Monoid.fg_of_finite))

/-- For every level $n \in \mathbb{N}$ and shift $\ell \in \mathbb{N}_0$, $\Gamma_\ell$ acts
transitively on level $n$ of $\mathcal{T}_X^{[\ell]}$. -/
theorem actsTransitivelyOnLevel_Gamma {G : Type*} [Group G] (N : ResidualChain G) (n ℓ : ℕ) :
    SeqTreeAut.ActsTransitivelyOnLevel (Gamma N ℓ) n := by
  induction n generalizing ℓ with
  | zero => exact SeqTreeAut.actsTransitivelyOnLevel_zero (Gamma N ℓ)
  | succ n ih =>
    have h1 : SeqTreeAut.ActsTransitivelyOnLevel (Gamma N ℓ) 1 := by
      classical
      rw [SeqTreeAut.actsTransitivelyOnLevel_iff]; refine ⟨fun u v ↦ ?_⟩
      obtain ⟨a, ha⟩ := LevelWord.singletonEquiv.surjective u
      obtain ⟨b, hb⟩ := LevelWord.singletonEquiv.surjective v
      obtain ⟨σ, hσ⟩ := exists_alt_apply_eq
        (by change 3 ≤ Fintype.card (Alphabet N ℓ); have := card_alphabet_ge_six N ℓ; omega) a b
      refine ⟨⟨bAut N ℓ σ, bAut_mem_Gamma N ℓ σ⟩, ?_⟩
      change bAut N ℓ σ • u = v
      rw [← ha, ← hb, SeqTreeAut.smul_singletonEquiv, firstLevelPerm_bAut, hσ]
    let v₀ : LevelWord (SeqTreeShift (Alphabet N) ℓ) 1 := LevelWord.singletonEquiv (Sum.inr .x)
    have hH_le : (Gamma N (ℓ + 1)).map (SeqTreeAut.shiftAddMulEquiv ℓ 1).symm.toMonoidHom ≤
        SeqTreeAut.vertexStabilizerSectionSubgroup (Gamma N ℓ) v₀ := by
      rintro _ ⟨γ, hγ, rfl⟩; rw [SeqTreeAut.mem_vertexStabilizerSectionSubgroup_iff]
      refine ⟨vertexLift N ℓ (Sum.inr .x) γ, ⟨vertexLift_mem_Gamma N ℓ _ hγ, ?_⟩, ?_⟩
      · rw [SeqTreeAut.smul_singletonEquiv, firstLevelPerm_vertexLift, Equiv.Perm.one_apply]
      · rw [SeqTreeAut.restrict_singletonEquiv, vertexLift_apply_eq_rigidLiftLetter,
          SeqTreeAut.restrictLetter_rigidLiftLetter_self]; rfl
    have hH_trans : SeqTreeAut.ActsTransitivelyOnLevel
        ((Gamma N (ℓ + 1)).map (SeqTreeAut.shiftAddMulEquiv ℓ 1).symm.toMonoidHom) n := by
      change SeqTreeAut.ActsTransitivelyOnLevel
        ((Gamma N (ℓ + 1)).map (SeqTreeAut.relabelMulEquiv
          (fun k ↦ Equiv.cast (congrArg (Alphabet N) (Nat.add_assoc ℓ 1 k)))).toMonoidHom) n
      rw [SeqTreeAut.actsTransitivelyOnLevel_map_relabelMulEquiv]; exact ih (ℓ + 1)
    rw [Nat.add_comm]
    exact SeqTreeAut.actsTransitivelyOnLevel_add_of_section h1 v₀ hH_le hH_trans

/-- Each subgroup `Gamma N ℓ` acts level-transitively on $\mathcal{T}_X^{[\ell]}$. -/
theorem isLevelTransitive_Gamma {G : Type*} [Group G] (N : ResidualChain G) (ℓ : ℕ) :
    SeqTreeAut.IsLevelTransitive (Gamma N ℓ) :=
  fun n ↦ actsTransitivelyOnLevel_Gamma N n ℓ

private lemma sectionAt_list_prod_vertexLift {G : Type*} [Group G] (N : ResidualChain G) (ℓ : ℕ)
    (l : List (Alphabet N ℓ)) (hl : l.Nodup)
    (f : Alphabet N ℓ → SeqTreeAut (SeqTreeShift (Alphabet N) (ℓ + 1))) (d : Alphabet N ℓ) :
    let P := (l.map fun c ↦ vertexLift N ℓ c (f c)).prod
    P.firstLevelPerm = 1 ∧ sectionAt N ℓ P d = if d ∈ l then f d else 1 := by
  induction l with
  | nil => simp
  | cons c cs ih =>
    rw [List.nodup_cons] at hl; obtain ⟨ih_perm, ih_sec⟩ := ih hl.2
    simp only [List.map_cons, List.prod_cons, SeqTreeAut.firstLevelPerm_mul,
      firstLevelPerm_vertexLift, ih_perm, one_mul, true_and]
    rw [sectionAt_mul, ih_perm, Equiv.Perm.coe_one, id_eq, ih_sec]
    by_cases hdc : d = c
    · subst hdc; simp [hl.1]
    · simp [hdc, sectionAt_vertexLift_of_ne N ℓ hdc]

private lemma eq_list_prod_vertexLift_sectionAt {G : Type*} [Group G] (N : ResidualChain G)
    (ℓ : ℕ) [Fintype (Alphabet N ℓ)]
    {g : SeqTreeAut (SeqTreeShift (Alphabet N) ℓ)} (hg : g.firstLevelPerm = 1) :
    g = ((Finset.univ : Finset (Alphabet N ℓ)).toList.map
      fun c ↦ vertexLift N ℓ c (sectionAt N ℓ g c)).prod := by
  classical
  have hprod := sectionAt_list_prod_vertexLift N ℓ
    (Finset.univ : Finset (Alphabet N ℓ)).toList (Finset.nodup_toList Finset.univ) (sectionAt N ℓ g)
  refine (eq_of_firstLevelPerm_eq_of_sectionAt_eq N ℓ ((hprod (Sum.inr .x)).1.trans hg.symm)
    fun d ↦ ?_).symm
  rw [(hprod d).2,
    ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_toList.mpr (Finset.mem_univ d)) h]

private lemma relabelMulEquiv_mem_levelStabilizer_top_iff {X Y : ℕ → Type*}
    (e : ∀ k, X k ≃ Y k) (n : ℕ) (g : SeqTreeAut X) :
    SeqTreeAut.relabelMulEquiv e g ∈ SeqTreeAut.levelStabilizer (⊤ : Subgroup (SeqTreeAut Y)) n ↔
      g ∈ SeqTreeAut.levelStabilizer (⊤ : Subgroup (SeqTreeAut X)) n := by
  simp only [SeqTreeAut.mem_levelStabilizer_iff_forall_fst_le, Subgroup.mem_top, true_and]
  refine ⟨fun h v hv ↦ ?_, fun h w hw ↦ ?_⟩
  · have hw := h (SeqTreeWord.relabelEquiv e v) (by simpa [SeqTreeWord.fst_relabelEquiv] using hv)
    rw [SeqTreeAut.relabelMulEquiv_apply, Equiv.symm_apply_apply] at hw
    exact (SeqTreeWord.relabelEquiv e).injective hw
  · rw [SeqTreeAut.relabelMulEquiv_apply,
      h _ (by simpa [SeqTreeWord.relabelEquiv_symm, SeqTreeWord.fst_relabelEquiv] using hw),
      Equiv.apply_symm_apply]

private lemma sectionAt_mem_levelStabilizer_of_succ {G : Type*} [Group G] (N : ResidualChain G)
    (ℓ n : ℕ) {g : SeqTreeAut (SeqTreeShift (Alphabet N) ℓ)}
    (hg : g ∈ SeqTreeAut.levelStabilizer (Gamma N ℓ) (n + 1)) :
    g.firstLevelPerm = 1 ∧ ∀ d : Alphabet N ℓ,
      sectionAt N ℓ g d ∈ SeqTreeAut.levelStabilizer (Gamma N (ℓ + 1)) n := by
  refine ⟨(SeqTreeAut.mem_levelStabilizer_one_iff.mp
    (SeqTreeAut.levelStabilizer_antitone (Gamma N ℓ) (by omega) hg)).2, fun d ↦ ?_⟩
  rw [SeqTreeAut.levelStabilizer_eq_inf_top]
  refine ⟨sectionAt_mem_Gamma N ℓ hg.1 d, ?_⟩
  have hres := ((SeqTreeAut.mem_levelStabilizer_top_add_iff 1 n g).mp
    (Nat.add_comm 1 n ▸ SeqTreeAut.levelStabilizer_mono le_top (n + 1) hg)).2
    (LevelWord.singletonEquiv d)
  rw [SeqTreeAut.restrict_singletonEquiv] at hres; rw [sectionAt_def]
  exact (relabelMulEquiv_mem_levelStabilizer_top_iff _ n (g.restrictLetter d)).mpr hres

private lemma vertexLift_mem_rigidLevelStabilizer_succ {G : Type*} [Group G] (N : ResidualChain G)
    (ℓ n : ℕ) (d : Alphabet N ℓ) {γ : SeqTreeAut (SeqTreeShift (Alphabet N) (ℓ + 1))}
    (hγ : γ ∈ SeqTreeAut.rigidLevelStabilizer (Gamma N (ℓ + 1)) n) :
    vertexLift N ℓ d γ ∈ SeqTreeAut.rigidLevelStabilizer (Gamma N ℓ) (n + 1) := by
  rw [Nat.add_comm n 1]
  have hle : SeqTreeAut.rigidLevelStabilizer (Gamma N (ℓ + 1)) n ≤
      (SeqTreeAut.rigidLevelStabilizer (Gamma N ℓ) (1 + n)).comap (vertexLift N ℓ d) := by
    rw [SeqTreeAut.rigidLevelStabilizer_def]
    refine iSup_le fun u γ₀ hγ₀ ↦ ?_
    let e : ∀ k, SeqTreeShift (Alphabet N) (ℓ + 1) k ≃
        SeqTreeShift (SeqTreeShift (Alphabet N) ℓ) 1 k :=
      fun k ↦ Equiv.cast (congrArg (Alphabet N) (Nat.add_assoc ℓ 1 k))
    let u' : LevelWord (SeqTreeShift (SeqTreeShift (Alphabet N) ℓ) 1) n := fun k ↦ e k.1 (u k)
    refine SeqTreeAut.rigidVertexStabilizer_le_rigidLevelStabilizer (Gamma N ℓ)
      (LevelWord.append (LevelWord.singletonEquiv d) u') ?_
    rw [SeqTreeAut.mem_rigidVertexStabilizer_iff]
    refine ⟨vertexLift_mem_Gamma N ℓ d (SeqTreeAut.rigidVertexStabilizer_le _ u hγ₀),
      fun z hz ↦ ?_⟩
    by_cases hz0 : z.1 = 0
    · rw [SeqTreeWord.eq_nil_iff_fst_eq_zero.mpr hz0, SeqTreeAut.apply_nil]
    · have hz_cons := SeqTreeWord.cons_head_drop_one hz0; rw [← hz_cons]
      by_cases hhd : z.head hz0 = d
      · rw [hhd, vertexLift_apply_eq_rigidLiftLetter, SeqTreeAut.rigidLiftLetter_cons]; congr 1
        change (SeqTreeAut.relabelMulEquiv e γ₀) (z.drop 1) = z.drop 1
        rw [SeqTreeAut.relabelMulEquiv_apply]
        have hnot_pref : ¬ (⟨n, u⟩ : SeqTreeWord (SeqTreeShift (Alphabet N) (ℓ + 1))) ≤_pref
            (SeqTreeWord.relabelEquiv e).symm (z.drop 1) := by
          intro hp; apply hz
          have hw' : (⟨1 + n, LevelWord.append (LevelWord.singletonEquiv d) u'⟩ :
              SeqTreeWord (SeqTreeShift (Alphabet N) ℓ)) = SeqTreeWord.cons d ⟨n, u'⟩ := rfl
          rw [← hz_cons, hhd, hw', SeqTreeWord.cons_isPrefix_cons_iff]
          have hre : SeqTreeWord.relabelEquiv e ⟨n, u⟩ = ⟨n, u'⟩ := rfl
          exact ⟨rfl, by simpa only [hre, Equiv.apply_symm_apply] using
            (SeqTreeWord.relabelEquiv_isPrefix_iff e).mpr hp⟩
        rw [hγ₀.2 _ hnot_pref, Equiv.apply_symm_apply]
      · have hnot_pref : ¬ (⟨1, LevelWord.singletonEquiv d⟩ :
            SeqTreeWord (SeqTreeShift (Alphabet N) ℓ)) ≤_pref
              SeqTreeWord.cons (z.head hz0) (z.drop 1) := by
          have h1 : (⟨1, LevelWord.singletonEquiv d⟩ :
              SeqTreeWord (SeqTreeShift (Alphabet N) ℓ)) = SeqTreeWord.cons d SeqTreeWord.nil :=
            (SeqTreeWord.append_nil_right (X := SeqTreeShift (Alphabet N) ℓ) _).symm
          rw [h1, SeqTreeWord.cons_isPrefix_cons_iff]; exact fun h ↦ hhd h.1.symm
        rw [vertexLift_apply_eq_rigidLiftLetter, SeqTreeAut.rigidLiftLetter_def]
        exact SeqTreeAut.rigidLift_of_not_isPrefix hnot_pref _
  exact hle hγ

/-- For every level $n \in \mathbb{N}$ and shift $\ell \in \mathbb{N}_0$, the ordinary level
stabilizer $\mathrm{St}_{\Gamma_\ell}(n)$ is contained in the rigid level stabilizer
$\mathrm{RiSt}_{\Gamma_\ell}(n)$. -/
theorem levelStabilizer_Gamma_le_rigidLevelStabilizer {G : Type*} [Group G] (N : ResidualChain G)
    (n ℓ : ℕ) :
    SeqTreeAut.levelStabilizer (Gamma N ℓ) n ≤
      SeqTreeAut.rigidLevelStabilizer (Gamma N ℓ) n := by
  induction n generalizing ℓ with
  | zero => rw [SeqTreeAut.levelStabilizer_zero, SeqTreeAut.rigidLevelStabilizer_zero]
  | succ n ih =>
    classical
    intro g hg
    obtain ⟨hg_perm, hsec⟩ := sectionAt_mem_levelStabilizer_of_succ N ℓ n hg
    rw [eq_list_prod_vertexLift_sectionAt N ℓ hg_perm]
    exact Subgroup.list_prod_mem _ fun x hx ↦ by
      obtain ⟨c, _, rfl⟩ := List.mem_map.mp hx
      exact vertexLift_mem_rigidLevelStabilizer_succ N ℓ n c (ih (ℓ + 1) (hsec c))

/-- For every level $n \in \mathbb{N}$ and shift $\ell \in \mathbb{N}_0$, the ordinary level
stabilizer $\mathrm{St}_{\Gamma_\ell}(n)$ equals $\mathrm{RiSt}_{\Gamma_\ell}(n)$. -/
theorem levelStabilizer_Gamma_eq_rigidLevelStabilizer {G : Type*} [Group G] (N : ResidualChain G)
    (n ℓ : ℕ) :
    SeqTreeAut.levelStabilizer (Gamma N ℓ) n =
      SeqTreeAut.rigidLevelStabilizer (Gamma N ℓ) n :=
  le_antisymm (levelStabilizer_Gamma_le_rigidLevelStabilizer N n ℓ)
    (SeqTreeAut.rigidLevelStabilizer_le_levelStabilizer (Gamma N ℓ) n)

/-- For each $\ell \in \mathbb{N}_0$, `Gamma N ℓ` is a branch subgroup of
$\mathrm{Aut}(\mathcal{T}_X^{[\ell]})$. -/
theorem isBranchSubgroup_Gamma {G : Type*} [Group G] (N : ResidualChain G) (ℓ : ℕ) :
    SeqTreeAut.IsBranchSubgroup (Gamma N ℓ) :=
  SeqTreeAut.IsBranchSubgroup.of_isLevelTransitive_of_levelStabilizer_le
    (isLevelTransitive_Gamma N ℓ) (fun n ↦ levelStabilizer_Gamma_le_rigidLevelStabilizer N n ℓ)

/-- For each $\ell \in \mathbb{N}_0$, `Gamma N ℓ` is an abstract branch group. -/
theorem isBranchGroup_Gamma {G : Type*} [Group G] (N : ResidualChain G) (ℓ : ℕ) :
    Group.IsBranchGroup (Gamma N ℓ) :=
  SeqTreeAut.IsBranchSubgroup.isBranchGroup
    (fun n ↦ two_le_natCard_alphabet N (ℓ + n)) (isBranchSubgroup_Gamma N ℓ)

/-! ### 4. Permutational Wreath Decomposition of $\Gamma_\ell$ -/

/-- Action of $B_\ell$ on $X_{\ell+1} \to \Gamma_{\ell+1}$ by $(b \cdot f)(d) =
f(\pi_1(b)^{-1}(d))$. -/
noncomputable def gammaWreathAct {G : Type*} [Group G] (N : ResidualChain G) (ℓ : ℕ) :
    BSubgroup N ℓ →* MulAut (Alphabet N ℓ → Gamma N (ℓ + 1)) :=
  (mulAutArrow : Equiv.Perm (Alphabet N ℓ) →* MulAut (Alphabet N ℓ → Gamma N (ℓ + 1))).comp
    (SeqTreeAut.firstLevelHom.comp (BSubgroup N ℓ).subtype)

theorem gammaWreathAct_def {G : Type*} [Group G] (N : ResidualChain G) (ℓ : ℕ) :
    gammaWreathAct N ℓ =
      (mulAutArrow : Equiv.Perm (Alphabet N ℓ) →* MulAut (Alphabet N ℓ → Gamma N (ℓ + 1))).comp
        (SeqTreeAut.firstLevelHom.comp (BSubgroup N ℓ).subtype) := by rfl

@[simp]
theorem gammaWreathAct_apply {G : Type*} [Group G] (N : ResidualChain G) (ℓ : ℕ)
    (b : BSubgroup N ℓ) (f : Alphabet N ℓ → Gamma N (ℓ + 1)) (d : Alphabet N ℓ) :
    gammaWreathAct N ℓ b f d = f (b.1.firstLevelPerm⁻¹ d) := by rfl

private lemma rootedAut_firstLevelPerm_eq_self {G : Type*} [Group G] (N : ResidualChain G) (ℓ : ℕ)
    (b : BSubgroup N ℓ) :
    SeqTreeAut.rootedAut (X := SeqTreeShift (Alphabet N) ℓ) b.1.firstLevelPerm = b.1 := by
  obtain ⟨σ, hσ⟩ := (mem_BSubgroup_iff N ℓ).mp b.2
  rw [← hσ, firstLevelPerm_bAut, bAut_eq_rootedAut]

private lemma wreathMk_mem_Gamma {G : Type*} [Group G] (N : ResidualChain G) (ℓ : ℕ)
    (w : (Alphabet N ℓ → Gamma N (ℓ + 1)) ⋊[gammaWreathAct N ℓ] BSubgroup N ℓ) :
    SeqTreeAut.wreathMk w.right.1.firstLevelPerm (fun x ↦
      (SeqTreeAut.shiftAddMulEquiv ℓ 1).symm (w.left (w.right.1.firstLevelPerm x)).1) ∈
        Gamma N ℓ := by
  classical
  let l := (Finset.univ : Finset (Alphabet N ℓ)).toList
  let P := (l.map fun d ↦ vertexLift N ℓ d (w.left d).1).prod
  have hP_mem : P ∈ Gamma N ℓ := Subgroup.list_prod_mem _ fun z hz ↦ by
    obtain ⟨d, _, rfl⟩ := List.mem_map.mp hz; exact vertexLift_mem_Gamma N ℓ d (w.left d).2
  have hsec := sectionAt_list_prod_vertexLift N ℓ l (Finset.nodup_toList Finset.univ)
    (fun d ↦ (w.left d).1)
  have heq : SeqTreeAut.wreathMk w.right.1.firstLevelPerm (fun x ↦
      (SeqTreeAut.shiftAddMulEquiv ℓ 1).symm (w.left (w.right.1.firstLevelPerm x)).1) =
      P * w.right.1 := by
    refine eq_of_firstLevelPerm_eq_of_sectionAt_eq N ℓ
      (by rw [SeqTreeAut.firstLevelPerm_wreathMk, SeqTreeAut.firstLevelPerm_mul,
        (hsec (Sum.inr .x)).1, one_mul]) fun x ↦ ?_
    rw [sectionAt_def, SeqTreeAut.restrictLetter_wreathMk, MulEquiv.apply_symm_apply,
      sectionAt_mul, sectionAt_eq_one_of_mem_BSubgroup N ℓ w.right.2 x, mul_one, (hsec _).2,
      ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_toList.mpr (Finset.mem_univ _)) h]
  exact heq ▸ (Gamma N ℓ).mul_mem hP_mem (BSubgroup_le_Gamma N ℓ w.right.2)

/-- Canonical wreath decomposition isomorphism
$\Gamma_\ell \xrightarrow{\sim} (\Gamma_{\ell+1})^{X_{\ell+1}} \rtimes B_\ell$. -/
noncomputable def gammaWreathEquiv {G : Type*} [Group G] (N : ResidualChain G) (ℓ : ℕ) :
    Gamma N ℓ ≃* (Alphabet N ℓ → Gamma N (ℓ + 1)) ⋊[gammaWreathAct N ℓ] BSubgroup N ℓ where
  toFun γ :=
    ⟨fun d ↦ ⟨sectionAt N ℓ γ.1 (γ.1.firstLevelPerm⁻¹ d), sectionAt_mem_Gamma N ℓ γ.2 _⟩,
      ⟨SeqTreeAut.rootedAut γ.1.firstLevelPerm, rootedAut_firstLevelPerm_mem_BSubgroup N ℓ γ.2⟩⟩
  invFun w := ⟨SeqTreeAut.wreathMk w.right.1.firstLevelPerm (fun x ↦
    (SeqTreeAut.shiftAddMulEquiv ℓ 1).symm (w.left (w.right.1.firstLevelPerm x)).1),
    wreathMk_mem_Gamma N ℓ w⟩
  left_inv γ := Subtype.ext <| eq_of_firstLevelPerm_eq_of_sectionAt_eq N ℓ
    (by simp) fun x ↦ by simp [sectionAt_def]
  right_inv w := SemidirectProduct.ext (funext fun d ↦ Subtype.ext <| by simp [sectionAt_def])
    (Subtype.ext <| by dsimp only; rw [SeqTreeAut.firstLevelPerm_wreathMk]
                       exact rootedAut_firstLevelPerm_eq_self N ℓ w.right)
  map_mul' γ₁ γ₂ := SemidirectProduct.ext
    (funext fun d ↦ Subtype.ext <| by
      simp [gammaWreathAct_apply, sectionAt_mul, SeqTreeAut.firstLevelPerm_mul, mul_inv_rev])
    (Subtype.ext <| by simp [SemidirectProduct.mul_right, SeqTreeAut.firstLevelPerm_mul, map_mul])

@[simp]
theorem gammaWreathEquiv_apply_left_coe {G : Type*} [Group G] (N : ResidualChain G) (ℓ : ℕ)
    (γ : Gamma N ℓ) (d : Alphabet N ℓ) :
    ((gammaWreathEquiv N ℓ γ).left d : SeqTreeAut (SeqTreeShift (Alphabet N) (ℓ + 1))) =
      sectionAt N ℓ γ.1 (γ.1.firstLevelPerm⁻¹ d) := by rfl

@[simp]
theorem gammaWreathEquiv_apply_right_coe {G : Type*} [Group G] (N : ResidualChain G) (ℓ : ℕ)
    (γ : Gamma N ℓ) :
    ((gammaWreathEquiv N ℓ γ).right : SeqTreeAut (SeqTreeShift (Alphabet N) ℓ)) =
      SeqTreeAut.rootedAut γ.1.firstLevelPerm := by rfl

theorem firstLevelPerm_gammaWreathEquiv_symm {G : Type*} [Group G] (N : ResidualChain G) (ℓ : ℕ)
    (w : (Alphabet N ℓ → Gamma N (ℓ + 1)) ⋊[gammaWreathAct N ℓ] BSubgroup N ℓ) :
    ((gammaWreathEquiv N ℓ).symm w : SeqTreeAut (SeqTreeShift (Alphabet N) ℓ)).firstLevelPerm =
      w.right.1.firstLevelPerm := by
  dsimp [gammaWreathEquiv]; exact SeqTreeAut.firstLevelPerm_wreathMk _ _

@[simp]
theorem sectionAt_gammaWreathEquiv_symm {G : Type*} [Group G] (N : ResidualChain G) (ℓ : ℕ)
    (w : (Alphabet N ℓ → Gamma N (ℓ + 1)) ⋊[gammaWreathAct N ℓ] BSubgroup N ℓ)
    (d : Alphabet N ℓ) :
    sectionAt N ℓ ((gammaWreathEquiv N ℓ).symm w : SeqTreeAut (SeqTreeShift (Alphabet N) ℓ)) d =
      (w.left (w.right.1.firstLevelPerm d)).1 := by
  dsimp [gammaWreathEquiv]
  rw [sectionAt_def, SeqTreeAut.restrictLetter_wreathMk, MulEquiv.apply_symm_apply]

/-! ### 5. Germs Along $\omega_\ell = (x_{\ell+1}, x_{\ell+2}, \ldots)$ -/

/-- The distinguished boundary ray $\omega_\ell := (x_{\ell+1}, x_{\ell+2}, \ldots) \in
\partial \mathcal{T}_X^{[\ell]}$. -/
def omegaRay {G : Type*} [Group G] (N : ResidualChain G) (ℓ : ℕ) :
    SeqTreeBoundary (SeqTreeShift (Alphabet N) ℓ) :=
  fun _ ↦ Sum.inr .x

@[simp]
theorem omegaRay_apply {G : Type*} [Group G] (N : ResidualChain G) (ℓ k : ℕ) :
    omegaRay N ℓ k = Sum.inr .x := by rfl

/-- Every automorphism $\widetilde{h}^{[\ell]}$ fixes $\omega_\ell$. -/
theorem tildeAut_smul_omegaRay {G : Type*} [Group G] (N : ResidualChain G) (ℓ : ℕ)
    (h : HGroup G) : tildeAut N ℓ h • omegaRay N ℓ = omegaRay N ℓ := by
  ext n; rw [SeqTreeBoundary.smul_apply]
  rcases n with _ | k
  · rw [tildeAut_smul_zero]; rfl
  · rw [tildeAut_smul_succ]
    have hkx : ((omegaRay N ℓ).takeLevel (k + 2)) ⟨k, by omega⟩ = Sum.inr .x := rfl
    split_ifs <;> simp_all [omegaRay]

/-- Every $\widetilde{h}^{[\ell]}$ lies in the stabilizer of $\omega_\ell$ inside
$\Gamma_\ell$. -/
theorem tildeAut_mem_stabilizer_omegaRay {G : Type*} [Group G] (N : ResidualChain G) (ℓ : ℕ)
    (h : HGroup G) :
    (⟨tildeAut N ℓ h, tildeAut_mem_Gamma N ℓ h⟩ : Gamma N ℓ) ∈
      MulAction.stabilizer (Gamma N ℓ) (omegaRay N ℓ) :=
  (MulAction.mem_stabilizer_iff).mpr (tildeAut_smul_omegaRay N ℓ h)

/-- Canonical homomorphism $\iota_\ell : H \to \mathcal{O}_{\Gamma_\ell}(\omega_\ell)$ sending
$h$ to the germ $\pi_{\omega_\ell}(\widetilde{h}^{[\ell]})$. -/
noncomputable def germHom {G : Type*} [Group G] (N : ResidualChain G) (ℓ : ℕ) :
    HGroup G →* MulAction.Germ (Gamma N ℓ) (omegaRay N ℓ) :=
  (MulAction.Germ.mk (Gamma N ℓ) (omegaRay N ℓ)).comp
    { toFun := fun h ↦
        ⟨⟨tildeAut N ℓ h, tildeAut_mem_Gamma N ℓ h⟩, tildeAut_mem_stabilizer_omegaRay N ℓ h⟩
      map_one' := Subtype.ext (Subtype.ext (map_one (tildeAut N ℓ)))
      map_mul' := fun h₁ h₂ ↦ Subtype.ext (Subtype.ext (map_mul (tildeAut N ℓ) h₁ h₂)) }

theorem germHom_apply {G : Type*} [Group G] (N : ResidualChain G) (ℓ : ℕ) (h : HGroup G) :
    germHom N ℓ h = MulAction.Germ.mk (Gamma N ℓ) (omegaRay N ℓ)
      ⟨⟨tildeAut N ℓ h, tildeAut_mem_Gamma N ℓ h⟩, tildeAut_mem_stabilizer_omegaRay N ℓ h⟩ := by
  rfl

private def witnessRay {G : Type*} [Group G] (N : ResidualChain G) (ℓ m : ℕ) (e : Extra5)
    (a : Alphabet N (ℓ + (m + 1))) : SeqTreeBoundary (SeqTreeShift (Alphabet N) ℓ) :=
  fun i ↦ if i = m then Sum.inr e else if hi : i = m + 1 then
    Equiv.cast (congrArg (Alphabet N) (congrArg (ℓ + ·) hi.symm)) a else Sum.inr .x

private lemma witnessRay_succ {G : Type*} [Group G] (N : ResidualChain G) (ℓ m : ℕ) (e : Extra5)
    (a : Alphabet N (ℓ + (m + 1))) : witnessRay N ℓ m e a (m + 1) = a := by
  have hne : m + 1 ≠ m := by omega
  simp only [witnessRay, hne, ↓reduceIte, ↓reduceDIte]; rfl

private lemma eq_one_of_restrict_omegaRay_eq_one {G : Type*} [Group G] (N : ResidualChain G)
    (n ℓ : ℕ) (h : HGroup G)
    (hres : (tildeAut N ℓ h).restrict ((omegaRay N ℓ).takeLevel n) = 1) : h = 1 := by
  have hlt : ∀ (m i : ℕ) (e : Extra5) (a : Alphabet N (ℓ + (m + 1))),
      i < m → witnessRay N ℓ m e a i = Sum.inr .x := fun m i e a hi ↦ by
    simp [witnessRay, show i ≠ m by omega, show i ≠ m + 1 by omega]
  have hstep : ∀ (k : ℕ) (e : Extra5) (a : Alphabet N (ℓ + (n + k + 1))),
      (if e = .y then (phiAction N (ℓ + (n + k + 1)) h.1 : Equiv.Perm _) a
       else if e = .z then (psiAction N (ℓ + (n + k + 1)) h.2 : Equiv.Perm _) a
       else a) = a := fun k e a ↦ by
    have htake : (witnessRay N ℓ (n + k) e a).takeLevel n = (omegaRay N ℓ).takeLevel n := by
      ext ⟨i, hi⟩; exact hlt (n + k) i e a (by omega)
    have h1 := SeqTreeBoundary.smul_append (tildeAut N ℓ h) ((omegaRay N ℓ).takeLevel n)
      ((witnessRay N ℓ (n + k) e a).shift n)
    rw [← SeqTreeBoundary.takeLevel_smul, tildeAut_smul_omegaRay, hres, one_smul, ← htake,
      SeqTreeBoundary.append_takeLevel_shift] at h1
    have hs := (congrArg (fun η : SeqTreeBoundary _ ↦ η (n + k + 1)) h1).trans
      (witnessRay_succ N ℓ (n + k) e a)
    rw [SeqTreeBoundary.smul_apply, tildeAut_smul_succ] at hs
    have hall : ∀ j : Fin (n + k + 2), j.1 < n + k →
        witnessRay N ℓ (n + k) e a j.1 = Sum.inr .x := fun j hj ↦ hlt _ _ e a hj
    have heq : witnessRay N ℓ (n + k) e a (n + k) = Sum.inr e := by simp [witnessRay]
    simp only [SeqTreeBoundary.takeLevel_apply, eq_true hall, heq, witnessRay_succ, ↓reduceIte]
      at hs
    cases e <;> simp_all
  have hg : h.1 = 1 := N.eq_one_of_forall_ge (ℓ + n + 1) fun m hm ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [show ℓ + n + 1 + k = ℓ + (n + k + 1) by omega, ← phiAction_eq_one_iff]
    exact Subtype.ext (Equiv.Perm.ext fun a ↦ hstep k .y a)
  have h2 : h.2 = 1 :=
    (injective_iff_map_eq_one _).mp (psiAction_injective N (ℓ + (n + 1))) _
      (Subtype.ext (Equiv.Perm.ext fun a ↦ by simpa using hstep 0 .z a))
  exact Prod.ext hg h2

/-- The homomorphism $\iota_\ell : H \to \mathcal{O}_{\Gamma_\ell}(\omega_\ell)$ is injective. -/
theorem germHom_injective {G : Type*} [Group G] (N : ResidualChain G) (ℓ : ℕ) :
    Function.Injective (germHom N ℓ) := by
  rw [injective_iff_map_eq_one]; intro h hh
  rw [germHom_apply, SeqTreeBoundary.germ_mk_eq_one_iff_exists_restrict_eq_one] at hh
  obtain ⟨n, hn⟩ := hh; exact eq_one_of_restrict_omegaRay_eq_one N n ℓ h hn

end

end Papers.arxiv_2509_12161
