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
public import PaperLib.Combinatorics.AssociationScheme.JordanConfig
public import PaperLib.Combinatorics.AssociationScheme.Rainbow
public import PaperLib.Combinatorics.AssociationScheme.RainbowFusion
public import PaperLib.Combinatorics.AssociationScheme.RelCoherentConfig

import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Subgroup.Centralizer

/-!
# Section 4 (Part 1): Centralizers, WL-Closure of Transitive Groups, and Tensor Decomposition

Formalizes the first half of Section 4 of Muzychuk–Pech–Woldar (*Classification of thin Jordan
schemes*, arXiv:2509.04068):

* `permRel`, `permRelSet`, and `prop_L894`: For a finite transitive subgroup
  $G \le \mathrm{Sym}(\Omega)$, the WL-closure `relCoherentClosure (permRelSet G)` equals the
  $2$-orbit configuration `orbitalRelSet (Subgroup.centralizer G) Ω`.
* `rightNucleusPermSubgroup`, `prop_L911`: For any loop $(S, \diamond)$, the centralizer of
  $\langle \{\ell_s \mid s \in S\} \rangle$ in $\mathrm{Sym}(S)$ equals $\widehat{N}_\rho =
  \{r_s \mid s \in N_\rho\}$, which acts semiregularly on $S$ and has cardinality
  `Nat.card (Loop.rightNucleus S)`.
* `restrictRelSet`, `relTensor`, `relTensorSet`, and `prop_L936_a`: Any $2$-orbit configuration of
  a semiregular subgroup $H \le \mathrm{Sym}(\Omega)$ on a nonempty finite set is combinatorially
  isomorphic to $(\Omega_1, C|_{\Omega_1}) \otimes \mathfrak{D}_k$.
-/

public section

open scoped Matrix
open AssociationScheme

namespace Papers.arxiv_2509_04068

/-! ### Section 4: WL-Closure of Transitive Permutation Groups (Proposition L894) -/

section TransitiveGroupWLClosure

/-- Graph relation $\{(x, \sigma(x)) \mid x \in \Omega\}$ of a permutation $\sigma \in
\mathrm{Sym}(\Omega)$. -/
def permRel {Ω : Type*} (σ : Equiv.Perm Ω) : Set (Ω × Ω) :=
  {p : Ω × Ω | σ p.1 = p.2}

@[simp] lemma mem_permRel_iff {Ω : Type*} {σ : Equiv.Perm Ω} {x y : Ω} :
    (x, y) ∈ permRel σ ↔ σ x = y := Iff.rfl

/-- Set of graph relations $\{ \{(x, g x)\} \mid g \in G \}$ of a subgroup
$G \le \mathrm{Sym}(\Omega)$. -/
def permRelSet {Ω : Type*} (G : Subgroup (Equiv.Perm Ω)) : Set (Set (Ω × Ω)) :=
  Set.range fun g : G ↦ permRel g.1

@[simp] lemma mem_permRelSet_iff {Ω : Type*} {G : Subgroup (Equiv.Perm Ω)} {s : Set (Ω × Ω)} :
    s ∈ permRelSet G ↔ ∃ g ∈ G, permRel g = s := by
  simp [permRelSet]

private lemma hadamard_relAdjMatrix {X F : Type*} [Semiring F] (s t : Set (X × X)) :
    Matrix.hadamard (relAdjMatrix F s) (relAdjMatrix F t) = relAdjMatrix F (s ∩ t) := by
  classical
  ext x y
  simp only [Matrix.hadamard_apply]
  by_cases hs : (x, y) ∈ s <;> by_cases ht : (x, y) ∈ t
  · simp [relAdjMatrix_apply_of_mem, hs, ht]
  · rw [relAdjMatrix_apply_of_mem hs, relAdjMatrix_apply_of_notMem ht, mul_zero]
    exact (relAdjMatrix_apply_of_notMem fun h : (x, y) ∈ s ∩ t ↦ ht h.2).symm
  · rw [relAdjMatrix_apply_of_notMem hs, relAdjMatrix_apply_of_mem ht, zero_mul]
    exact (relAdjMatrix_apply_of_notMem fun h : (x, y) ∈ s ∩ t ↦ hs h.1).symm
  · rw [relAdjMatrix_apply_of_notMem hs, relAdjMatrix_apply_of_notMem ht, zero_mul]
    exact (relAdjMatrix_apply_of_notMem fun h : (x, y) ∈ s ∩ t ↦ hs h.1).symm

private lemma relAdjMatrix_biInter_mem_coherentAlgebra {X : Type*} [Fintype X] [DecidableEq X]
    (W : CoherentAlgebra X) {ι : Type*} (S : Finset ι) (f : ι → Set (X × X))
    (hf : ∀ i ∈ S, relAdjMatrix ℂ (f i) ∈ W) :
    relAdjMatrix ℂ (⋂ i ∈ S, f i) ∈ W := by
  classical
  induction S using Finset.induction with
  | empty =>
    have huniv : (⋂ i ∈ (∅ : Finset ι), f i) = Set.univ := by simp
    have hall : relAdjMatrix ℂ (Set.univ : Set (X × X)) = allOnes X ℂ := by
      ext x y; simp [relAdjMatrix_apply_of_mem, allOnes_apply]
    rw [huniv, hall]
    exact W.allOnes_mem
  | @insert a s ha ih =>
    have hinter : (⋂ i ∈ insert a s, f i) = f a ∩ ⋂ i ∈ s, f i := by
      ext p; simp [Finset.mem_insert]
    rw [hinter, ← hadamard_relAdjMatrix]
    exact W.hadamard_mem (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- **Proposition (L894)**: Let $\Omega$ be a finite set and let $G \le \mathrm{Sym}(\Omega)$
be a transitive subgroup. Then the Weisfeiler–Leman closure of $G$ equals the $2$-orbit
configuration of the centralizer $H := C_{\mathrm{Sym}(\Omega)}(G)$. -/
theorem prop_L894 {Ω : Type*} [Finite Ω] (G : Subgroup (Equiv.Perm Ω))
    [MulAction.IsPretransitive G Ω] :
    relCoherentClosure (permRelSet G) =
      orbitalRelSet (Subgroup.centralizer (G : Set (Equiv.Perm Ω))) Ω := by
  let H := Subgroup.centralizer (G : Set (Equiv.Perm Ω))
  rcases isEmpty_or_nonempty Ω with hemp | hne
  · ext s
    constructor <;> intro hs
    · obtain ⟨⟨x, _⟩, _⟩ :=
        (isRelCoherentConfig_relCoherentClosure (permRelSet G)).isRelRainbow.nonempty hs
      exact hemp.elim x
    · obtain ⟨⟨x, _⟩, _⟩ := (isRelCoherentConfig_orbitalRelSet H Ω).isRelRainbow.nonempty hs
      exact hemp.elim x
  · cases nonempty_fintype Ω
    classical
    let _ : Fintype G := Fintype.ofFinite _
    let W := coherentClosure (relAdjMatrix ℂ '' permRelSet G)
    let C := isRelCoherentConfig_orbitalRelSet H Ω
    have halg : W = C.coherentAlgebra := by
      refine le_antisymm ?_ ?_
      · rw [coherentClosure_le_iff]
        rintro _ ⟨s, hs, rfl⟩
        rw [mem_permRelSet_iff] at hs
        obtain ⟨g, hgG, rfl⟩ := hs
        change relAdjMatrix ℂ (permRel g) ∈ C.coherentAlgebra
        rw [IsRelCoherentConfig.mem_coherentAlgebra_iff, mem_rainbowAlgebra_iff]
        let _ : Fintype (Orbital H Ω) := Fintype.ofFinite _
        let orbSub := Finset.univ.filter fun ω : Orbital H Ω ↦
          MulAction.orbitRel.Quotient.orbit ω ⊆ permRel g
        have hsum : relAdjMatrix ℂ (permRel g) =
            ∑ ω ∈ orbSub, relAdjMatrix ℂ (MulAction.orbitRel.Quotient.orbit ω) := by
          ext x y
          rw [Matrix.sum_apply]
          by_cases hxy : (x, y) ∈ permRel g
          · rw [relAdjMatrix_apply_of_mem hxy]
            let q : Orbital H Ω := Quotient.mk (MulAction.orbitRel H (Ω × Ω)) (x, y)
            have hq_sub : MulAction.orbitRel.Quotient.orbit q ⊆ permRel g := by
              rintro ⟨x', y'⟩ hp
              obtain ⟨h, hh⟩ := Quotient.exact (MulAction.orbitRel.Quotient.mem_orbit.mp hp)
              have hx' : h.1 x = x' := congrArg Prod.fst hh
              have hy' : h.1 y = y' := congrArg Prod.snd hh
              have hcomm : g * h.1 = h.1 * g := Subgroup.mem_centralizer_iff.mp h.2 g hgG
              have hgxy : g x = y := hxy
              change g x' = y'
              rw [← hx', ← hy']
              calc g (h.1 x) = (g * h.1) x := rfl
                _ = (h.1 * g) x := by rw [hcomm]
                _ = h.1 (g x) := rfl
                _ = h.1 y := by rw [hgxy]
            have hq_mem : q ∈ orbSub := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq_sub⟩
            symm
            rw [Finset.sum_eq_single_of_mem q hq_mem]
            · exact relAdjMatrix_apply_of_mem (MulAction.orbitRel.Quotient.mem_orbit.mpr rfl)
            · intro ω _ hne_q
              refine relAdjMatrix_apply_of_notMem fun hmem ↦ hne_q ?_
              exact (MulAction.orbitRel.Quotient.mem_orbit.mp hmem).symm
          · rw [relAdjMatrix_apply_of_notMem hxy]
            symm
            refine Finset.sum_eq_zero fun ω hω ↦ relAdjMatrix_apply_of_notMem fun hmem ↦ hxy ?_
            exact (Finset.mem_filter.mp hω).2 hmem
        rw [hsum]
        refine Submodule.sum_mem _ fun ω _ ↦ Submodule.subset_span ?_
        exact ⟨MulAction.orbitRel.Quotient.orbit ω, ⟨ω, rfl⟩, rfl⟩
      · rw [CoherentAlgebra.le_iff]
        intro M hM
        rw [IsRelCoherentConfig.mem_coherentAlgebra_iff, mem_rainbowAlgebra_iff] at hM
        induction hM using Submodule.span_induction with
        | mem _ hs =>
          rcases hs with ⟨_, ⟨ω, rfl⟩, rfl⟩
          refine Quotient.inductionOn ω fun ⟨ω₁, ω₂⟩ ↦ ?_
          let F : Finset G := Finset.univ.filter fun g : G ↦ g.1 ω₁ = ω₂
          have heq_orb : (⋂ g ∈ F, permRel g.1) =
              MulAction.orbitRel.Quotient.orbit
                (Quotient.mk (MulAction.orbitRel H (Ω × Ω)) (ω₁, ω₂)) := by
            ext ⟨x, y⟩
            simp only [Set.mem_iInter, Finset.mem_filter, Finset.mem_univ, true_and,
              mem_permRel_iff, F]
            constructor
            · intro hall
              obtain ⟨g₀, hg₀⟩ := MulAction.exists_smul_eq G ω₁ ω₂
              have hg₀_xy : g₀.1 x = y := hall g₀ hg₀
              have hstab_le : MulAction.stabilizer G ω₁ ≤ MulAction.stabilizer G x := by
                intro k hk
                have hgk : (g₀ * k).1 ω₁ = ω₂ := by
                  change g₀.1 (k.1 ω₁) = ω₂
                  rw [show k.1 ω₁ = ω₁ from hk]
                  exact hg₀
                have hgk_xy : (g₀ * k).1 x = y := hall (g₀ * k) hgk
                change g₀.1 (k.1 x) = y at hgk_xy
                exact g₀.1.injective (hgk_xy.trans hg₀_xy.symm)
              have horb_eq : ∀ z : Ω, (MulAction.orbit G z : Set Ω) = Set.univ := fun z ↦
                Set.eq_univ_iff_forall.mpr fun w ↦ MulAction.exists_smul_eq G z w
              have hcard_orb_ω₁ : Nat.card (MulAction.orbit G ω₁) = Nat.card Ω := by
                rw [horb_eq ω₁]
                exact Nat.card_congr (Equiv.Set.univ Ω)
              have hcard_orb_x : Nat.card (MulAction.orbit G x) = Nat.card Ω := by
                rw [horb_eq x]
                exact Nat.card_congr (Equiv.Set.univ Ω)
              have hcard_orb : Fintype.card (MulAction.orbit G ω₁) =
                  Fintype.card (MulAction.orbit G x) := by
                rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
                  hcard_orb_ω₁, hcard_orb_x]
              have hcard_stab : Fintype.card (MulAction.stabilizer G ω₁) =
                  Fintype.card (MulAction.stabilizer G x) := by
                have hc1 := MulAction.card_orbit_mul_card_stabilizer_eq_card_group G ω₁
                have hc2 := MulAction.card_orbit_mul_card_stabilizer_eq_card_group G x
                rw [hcard_orb] at hc1
                have hpos : 0 < Fintype.card (MulAction.orbit G x) := by
                  rw [← Nat.card_eq_fintype_card, hcard_orb_x]
                  exact Nat.card_pos
                exact Nat.eq_of_mul_eq_mul_left hpos (hc1.trans hc2.symm)
              have hstab_eq : MulAction.stabilizer G ω₁ = MulAction.stabilizer G x :=
                Subgroup.eq_of_le_of_card_ge hstab_le (by
                  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hcard_stab])
              let chooseG : ∀ ω : Ω, {g : G // g.1 ω₁ = ω} := fun ω ↦
                ⟨Classical.choose (MulAction.exists_smul_eq G ω₁ ω),
                  Classical.choose_spec (MulAction.exists_smul_eq G ω₁ ω)⟩
              let f : Ω → Ω := fun ω ↦ (chooseG ω).1.1 x
              have hf_eq : ∀ (g : G) (ω : Ω), g.1 ω₁ = ω → f ω = g.1 x := fun g ω hgw ↦ by
                have hmem : (chooseG ω).1⁻¹ * g ∈ MulAction.stabilizer G ω₁ := by
                  change ((chooseG ω).1⁻¹).1 (g.1 ω₁) = ω₁
                  rw [hgw]
                  exact (chooseG ω).1.1.symm_apply_eq.mpr (chooseG ω).2.symm
                rw [hstab_eq] at hmem
                have hx' : ((chooseG ω).1⁻¹ * g).1 x = x := hmem
                change ((chooseG ω).1⁻¹).1 (g.1 x) = x at hx'
                exact ((chooseG ω).1.1.symm_apply_eq.mp hx').symm
              have hf_inj : Function.Injective f := fun ω ω' hff ↦ by
                have hmem : (chooseG ω').1⁻¹ * (chooseG ω).1 ∈ MulAction.stabilizer G x := by
                  change ((chooseG ω').1⁻¹).1 ((chooseG ω).1.1 x) = x
                  rw [show (chooseG ω).1.1 x = (chooseG ω').1.1 x from hff]
                  exact (chooseG ω').1.1.left_inv x
                rw [← hstab_eq] at hmem
                have hω' : ((chooseG ω').1⁻¹ * (chooseG ω).1).1 ω₁ = ω₁ := hmem
                change ((chooseG ω').1⁻¹).1 ((chooseG ω).1.1 ω₁) = ω₁ at hω'
                rw [(chooseG ω).2] at hω'
                exact ((chooseG ω').1.1.symm_apply_eq.mp hω').trans (chooseG ω').2
              let h : Equiv.Perm Ω := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
              have hh_mem : h ∈ H := by
                rw [Subgroup.mem_centralizer_iff]
                intro a ha
                ext ω
                obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G ω₁ ω
                have hg' : g.1 ω₁ = ω := hg
                have h1 : (a * h) ω = a (f ω) := rfl
                have h2 : (h * a) ω = f (a ω) := rfl
                have hag : (⟨a, ha⟩ * g : G).1 ω₁ = a ω := by
                  change a (g.1 ω₁) = a ω; rw [hg']
                rw [h1, h2, hf_eq g ω hg', hf_eq (⟨a, ha⟩ * g) (a ω) hag]
                rfl
              exact MulAction.orbitRel.Quotient.mem_orbit.mpr
                (Quotient.sound ⟨⟨h, hh_mem⟩, Prod.ext
                  (show h ω₁ = x from hf_eq 1 ω₁ rfl)
                  (show h ω₂ = y from (hf_eq g₀ ω₂ hg₀).trans hg₀_xy)⟩)
            · intro horb g hg
              obtain ⟨⟨h, hh⟩, hh_eq⟩ :=
                Quotient.exact (MulAction.orbitRel.Quotient.mem_orbit.mp horb)
              have hx : h ω₁ = x := congrArg Prod.fst hh_eq
              have hy : h ω₂ = y := congrArg Prod.snd hh_eq
              have hcomm : g.1 * h = h * g.1 := Subgroup.mem_centralizer_iff.mp hh g.1 g.2
              rw [← hx, ← hy]
              calc g.1 (h ω₁) = (g.1 * h) ω₁ := rfl
                _ = (h * g.1) ω₁ := by rw [hcomm]
                _ = h (g.1 ω₁) := rfl
                _ = h ω₂ := by rw [hg]
          change relAdjMatrix ℂ (MulAction.orbitRel.Quotient.orbit ⟦(ω₁, ω₂)⟧) ∈ W
          rw [← heq_orb]
          exact relAdjMatrix_biInter_mem_coherentAlgebra W F (fun g : G ↦ permRel g.1) fun g _ ↦
            subset_coherentClosure _
              (Set.mem_image_of_mem _ (mem_permRelSet_iff.mpr ⟨g.1, g.2, rfl⟩))
        | zero => exact W.zero_mem
        | add _ _ _ _ ih1 ih2 => exact W.add_mem ih1 ih2
        | smul c _ _ ih => exact W.smul_mem c ih
    rw [relCoherentClosure_eq_relSet]
    change W.toCoherentJordanAlgebra.relSet = orbitalRelSet H Ω
    rw [halg, IsRelCoherentConfig.coherentAlgebra_toCoherentJordanAlgebra,
      relSet_coherentJordanAlgebra]

end TransitiveGroupWLClosure

/-! ### Section 4: Centralizer of Left Multiplications in a Loop (Proposition L911) -/

section LoopCentralizer

/-- Subgroup $\widehat{N}_\rho := \{r_s \mid s \in N_\rho\} \le \mathrm{Sym}(S)$ of right
multiplications by elements of the right nucleus of a loop $S$. -/
def rightNucleusPermSubgroup (S : Type*) [Loop S] : Subgroup (Equiv.Perm S) where
  carrier := Set.range fun s : Loop.rightNucleus S ↦ Quasigroup.rightMulPerm s.1
  mul_mem' := by
    rintro _ _ ⟨⟨a, ha⟩, rfl⟩ ⟨⟨b, hb⟩, rfl⟩
    refine ⟨⟨b * a, Loop.mul_mem_rightNucleus hb ha⟩, ?_⟩
    ext x
    simp only [Equiv.Perm.mul_apply, Quasigroup.rightMulPerm_apply]
    exact (ha x b).symm
  one_mem' := by
    refine ⟨⟨1, Loop.one_mem_rightNucleus⟩, ?_⟩
    ext x
    simp
  inv_mem' := by
    rintro _ ⟨⟨a, ha⟩, rfl⟩
    let ain := Quasigroup.rdiv (1 : S) a
    have hain_l : ain * a = 1 := Quasigroup.rdiv_mul_cancel 1 a
    have hain_r : a * ain = 1 := Quasigroup.mul_right_cancel (x := a) <| by
      rw [ha a ain, hain_l, mul_one, one_mul]
    have hain_mem : ain ∈ Loop.rightNucleus S := fun x y ↦ by
      apply Quasigroup.mul_right_cancel (x := a)
      rw [ha (x * y) ain, hain_l, mul_one, ha x (y * ain), ha y ain, hain_l, mul_one]
    refine ⟨⟨ain, hain_mem⟩, ?_⟩
    ext x
    simp only [Quasigroup.rightMulPerm_apply, Equiv.Perm.inv_def,
      Quasigroup.rightMulPerm_symm_apply]
    exact (Quasigroup.rdiv_eq_iff.mpr (by rw [ha x ain, hain_l, mul_one])).symm

@[simp] lemma mem_rightNucleusPermSubgroup_iff {S : Type*} [Loop S] {φ : Equiv.Perm S} :
    φ ∈ rightNucleusPermSubgroup S ↔
      ∃ s ∈ Loop.rightNucleus S, Quasigroup.rightMulPerm s = φ :=
  ⟨fun ⟨⟨s, hs⟩, h⟩ ↦ ⟨s, hs, h⟩, fun ⟨s, hs, h⟩ ↦ ⟨⟨s, hs⟩, h⟩⟩

/-- The group $\langle \{\ell_s \mid s \in S\} \rangle \le \mathrm{Sym}(S)$ acts transitively on
$S$. -/
lemma isPretransitive_closure_leftMulPerm (S : Type*) [Loop S] :
    MulAction.IsPretransitive
      (Subgroup.closure (Set.range (Quasigroup.leftMulPerm (Q := S)))) S :=
  ⟨fun x y ↦ ⟨⟨Quasigroup.leftMulPerm (Quasigroup.rdiv y x),
      Subgroup.subset_closure ⟨Quasigroup.rdiv y x, rfl⟩⟩,
    Quasigroup.rdiv_mul_cancel y x⟩⟩

/-- **Proposition (L911)**: For any loop $(S, \diamond)$ and $G = \langle \{\ell_s\}_{s \in S}
\rangle \le \mathrm{Sym}(S)$, the centralizer $C_{\mathrm{Sym}(S)}(G)$ coincides with
$\widehat{N}_\rho = \{r_s \mid s \in N_\rho\}$. Moreover, `rightNucleusPermSubgroup S` acts
semiregularly on $S$ and has cardinality `Nat.card (Loop.rightNucleus S)`. -/
theorem prop_L911 (S : Type*) [Loop S] :
    Subgroup.centralizer
        (Subgroup.closure (Set.range (Quasigroup.leftMulPerm (Q := S))) :
          Set (Equiv.Perm S)) =
      rightNucleusPermSubgroup S ∧
      (∀ (h : rightNucleusPermSubgroup S) (x : S), h • x = x → h = 1) ∧
      Nat.card (rightNucleusPermSubgroup S) = Nat.card (Loop.rightNucleus S) := by
  have hcen : Subgroup.centralizer
      (Subgroup.closure (Set.range (Quasigroup.leftMulPerm (Q := S))) :
        Set (Equiv.Perm S)) = rightNucleusPermSubgroup S := by
    rw [Subgroup.centralizer_closure]
    ext φ
    rw [Subgroup.mem_centralizer_iff, mem_rightNucleusPermSubgroup_iff]
    constructor
    · intro hφ
      refine ⟨φ 1, fun x y ↦ ?_, ?_⟩
      · have hcomm := congrArg (fun p : Equiv.Perm S ↦ p y)
          (hφ (Quasigroup.leftMulPerm x) ⟨x, rfl⟩).symm
        have h1 : φ (x * 1) = x * φ 1 := congrArg (fun p : Equiv.Perm S ↦ p 1)
          (hφ (Quasigroup.leftMulPerm x) ⟨x, rfl⟩).symm
        have h2 : φ (y * 1) = y * φ 1 := congrArg (fun p : Equiv.Perm S ↦ p 1)
          (hφ (Quasigroup.leftMulPerm y) ⟨y, rfl⟩).symm
        have h3 : φ ((x * y) * 1) = (x * y) * φ 1 := congrArg (fun p : Equiv.Perm S ↦ p 1)
          (hφ (Quasigroup.leftMulPerm (x * y)) ⟨x * y, rfl⟩).symm
        simp only [Equiv.Perm.mul_apply, Quasigroup.leftMulPerm_apply, mul_one] at hcomm h1 h2 h3
        rw [← h3, hcomm, h2]
      · ext x
        have h1 := congrArg (fun p : Equiv.Perm S ↦ p 1)
          (hφ (Quasigroup.leftMulPerm x) ⟨x, rfl⟩).symm
        simp only [Equiv.Perm.mul_apply, Quasigroup.leftMulPerm_apply, mul_one] at h1
        exact h1.symm
    · rintro ⟨s, hs, rfl⟩ _ ⟨u, rfl⟩
      ext v
      simp only [Equiv.Perm.mul_apply, Quasigroup.leftMulPerm_apply, Quasigroup.rightMulPerm_apply]
      exact (hs u v).symm
  refine ⟨hcen, ?_, ?_⟩
  · rintro ⟨φ, hφ⟩ x hx
    obtain ⟨s, hs, rfl⟩ := mem_rightNucleusPermSubgroup_iff.mp hφ
    have hxs : x * s = x := hx
    have hs1 : s = 1 := Quasigroup.mul_left_cancel (hxs.trans (mul_one x).symm)
    apply Subtype.ext
    ext y
    simp [hs1]
  · refine Nat.card_congr
      { toFun := fun φ ↦ ⟨φ.1 1, by
          obtain ⟨s, hs, hφs⟩ := mem_rightNucleusPermSubgroup_iff.mp φ.2
          rw [← hφs, Quasigroup.rightMulPerm_apply, one_mul]
          exact hs⟩
        invFun := fun s ↦ ⟨Quasigroup.rightMulPerm s.1,
          mem_rightNucleusPermSubgroup_iff.mpr ⟨s.1, s.2, rfl⟩⟩
        left_inv := fun ⟨φ, hφ⟩ ↦ by
          apply Subtype.ext
          obtain ⟨s, _, rfl⟩ := mem_rightNucleusPermSubgroup_iff.mp hφ
          ext x
          simp
        right_inv := fun ⟨s, hs⟩ ↦ Subtype.ext (one_mul s) }

end LoopCentralizer

/-! ### Section 4.1(a): Tensor Decomposition of Semiregular Orbital Configurations -/

section TensorDecomposition

/-- Restriction $R|_A := \{r \cap (A \times A) \mid r \in R\} \setminus \{\emptyset\}$ of a
relational family $R$ on $\Omega$ to a subset $A \subseteq \Omega$. -/
def restrictRelSet {Ω : Type*} (A : Set Ω) (R : Set (Set (Ω × Ω))) : Set (Set (A × A)) :=
  {s : Set (A × A) | s.Nonempty ∧ ∃ r ∈ R, s = {p : A × A | (p.1.1, p.2.1) ∈ r}}

/-- Relational tensor product $s_1 \otimes s_2$ on $X \times Y$. -/
def relTensor {X Y : Type*} (s₁ : Set (X × X)) (s₂ : Set (Y × Y)) :
    Set ((X × Y) × (X × Y)) :=
  {p : (X × Y) × (X × Y) | (p.1.1, p.2.1) ∈ s₁ ∧ (p.1.2, p.2.2) ∈ s₂}

@[simp] lemma mem_relTensor_iff {X Y : Type*} {s₁ : Set (X × X)} {s₂ : Set (Y × Y)}
    {x₁ y₁ : X} {x₂ y₂ : Y} :
    ((x₁, x₂), (y₁, y₂)) ∈ relTensor s₁ s₂ ↔ (x₁, y₁) ∈ s₁ ∧ (x₂, y₂) ∈ s₂ := Iff.rfl

/-- Relational tensor product $S_1 \otimes S_2 = \{s_1 \otimes s_2 \mid s_1 \in S_1, s_2 \in S_2\}$
of two relation families. -/
def relTensorSet {X Y : Type*} (S₁ : Set (Set (X × X))) (S₂ : Set (Set (Y × Y))) :
    Set (Set ((X × Y) × (X × Y))) :=
  {s | ∃ s₁ ∈ S₁, ∃ s₂ ∈ S₂, s = relTensor s₁ s₂}

@[simp] lemma mem_relTensorSet_iff {X Y : Type*} {S₁ : Set (Set (X × X))}
    {S₂ : Set (Set (Y × Y))} {s : Set ((X × Y) × (X × Y))} :
    s ∈ relTensorSet S₁ S₂ ↔ ∃ s₁ ∈ S₁, ∃ s₂ ∈ S₂, s = relTensor s₁ s₂ := Iff.rfl

/-- **Proposition (L936(a))**: Let $\mathfrak{C} = (\Omega, C)$ be the $2$-orbit configuration of
a semiregular subgroup $H \le \mathrm{Sym}(\Omega)$ on a nonempty finite set $\Omega$, let
$\Omega_1 = H \cdot \omega_0$ be an $H$-orbit, and let $k$ be the number of $H$-orbits on
$\Omega$. Then $\mathfrak{C} \cong (\Omega_1, C|_{\Omega_1}) \otimes \mathfrak{D}_k$, and
moreover $(\Omega_1, C|_{\Omega_1})$ is a thin association scheme. -/
theorem prop_L936_a {Ω : Type*} [Finite Ω] (H : Subgroup (Equiv.Perm Ω))
    (hsemi : ∀ (h : H) (x : Ω), h • x = x → h = 1) (ω₀ : Ω) :
    let Ω₁ := MulAction.orbit H ω₀
    let k := Nat.card (Quotient (MulAction.orbitRel H Ω))
    let C := orbitalRelSet H Ω
    IsRelCoherentConfig (restrictRelSet Ω₁ C) ∧
      IsHomogeneousRelRainbow (restrictRelSet Ω₁ C) ∧
      IsThinRelRainbow (restrictRelSet Ω₁ C) ∧
      Nonempty
        (RelRainbowIso C (relTensorSet (restrictRelSet Ω₁ C) (discreteRelRainbow (Fin k)))) := by
  classical
  intro Ω₁ k C
  let _ : MulAction H Ω₁ :=
    { smul := fun h x ↦ ⟨h • x.1, by
        obtain ⟨g, hg⟩ := x.2
        exact ⟨h * g, by
          change (h * g) • ω₀ = h • x.1
          rw [mul_smul, show g • ω₀ = x.1 from hg]⟩⟩
      one_smul := fun x ↦ Subtype.ext (one_smul H x.1)
      mul_smul := fun h₁ h₂ x ↦ Subtype.ext (mul_smul h₁ h₂ x.1) }
  have hsemi₁ : ∀ (h : H) (x : Ω₁), h • x = x → h = 1 := fun h x hx ↦
    hsemi h x.1 (congrArg Subtype.val hx)
  have hC₁_eq : restrictRelSet Ω₁ C = orbitalRelSet H Ω₁ := by
    ext s
    simp only [restrictRelSet, Set.mem_ofPred_eq, orbitalRelSet_def, Set.mem_range, C]
    constructor
    · rintro ⟨⟨⟨x, y⟩, hxy⟩, _, ⟨ω, rfl⟩, rfl⟩
      refine ⟨Quotient.mk (MulAction.orbitRel H (Ω₁ × Ω₁)) (x, y), ?_⟩
      ext ⟨u, v⟩
      simp only [Set.mem_ofPred_eq]
      have hmem : (x.1, y.1) ∈ MulAction.orbitRel.Quotient.orbit ω := hxy
      constructor
      · intro huv
        obtain ⟨h, hh⟩ := Quotient.exact (MulAction.orbitRel.Quotient.mem_orbit.mp huv)
        have hq : Quotient.mk (MulAction.orbitRel H (Ω × Ω)) (u.1, v.1) =
            Quotient.mk (MulAction.orbitRel H (Ω × Ω)) (x.1, y.1) :=
          Quotient.sound ⟨h, Prod.ext (congrArg (fun z : Ω₁ ↦ z.1) (congrArg Prod.fst hh))
            (congrArg (fun z : Ω₁ ↦ z.1) (congrArg Prod.snd hh))⟩
        exact MulAction.orbitRel.Quotient.mem_orbit.mpr
          (hq.trans (MulAction.orbitRel.Quotient.mem_orbit.mp hmem))
      · intro huv1
        obtain ⟨h, hh⟩ := Quotient.exact ((MulAction.orbitRel.Quotient.mem_orbit.mp huv1).trans
          (MulAction.orbitRel.Quotient.mem_orbit.mp hmem).symm)
        have hq : Quotient.mk (MulAction.orbitRel H (Ω₁ × Ω₁)) (u, v) =
            Quotient.mk (MulAction.orbitRel H (Ω₁ × Ω₁)) (x, y) :=
          Quotient.sound ⟨h, Prod.ext (Subtype.ext (congrArg Prod.fst hh))
            (Subtype.ext (congrArg Prod.snd hh))⟩
        exact MulAction.orbitRel.Quotient.mem_orbit.mpr hq
    · rintro ⟨ω, rfl⟩
      refine ⟨⟨ω.out, MulAction.orbitRel.Quotient.mem_orbit.mpr (Quotient.out_eq ω)⟩,
        MulAction.orbitRel.Quotient.orbit
          (Quotient.mk (MulAction.orbitRel H (Ω × Ω)) (ω.out.1.1, ω.out.2.1)),
        ⟨_, rfl⟩, ?_⟩
      ext ⟨u, v⟩
      simp only [MulAction.orbitRel.Quotient.mem_orbit, Set.mem_ofPred_eq]
      constructor
      · intro horb
        obtain ⟨h, hh⟩ := Quotient.exact (horb.trans (Quotient.out_eq ω).symm)
        exact Quotient.sound ⟨h, Prod.ext (congrArg (fun z : Ω₁ ↦ z.1) (congrArg Prod.fst hh))
          (congrArg (fun z : Ω₁ ↦ z.1) (congrArg Prod.snd hh))⟩
      · intro horb
        obtain ⟨h, hh⟩ := Quotient.exact horb
        have hq : Quotient.mk (MulAction.orbitRel H (Ω₁ × Ω₁)) (u, v) =
            Quotient.mk (MulAction.orbitRel H (Ω₁ × Ω₁)) ω.out :=
          Quotient.sound ⟨h, Prod.ext (Subtype.ext (congrArg Prod.fst hh))
            (Subtype.ext (congrArg Prod.snd hh))⟩
        exact hq.trans (Quotient.out_eq ω)
  have hC₁_cfg : IsRelCoherentConfig (restrictRelSet Ω₁ C) :=
    hC₁_eq ▸ isRelCoherentConfig_orbitalRelSet H Ω₁
  have hC₁_thin : IsThinRelRainbow (restrictRelSet Ω₁ C) :=
    hC₁_eq ▸ isThinRelRainbow_orbitalRelSet_of_semiregular H Ω₁ hsemi₁
  have hC₁_hom : IsHomogeneousRelRainbow (restrictRelSet Ω₁ C) := by
    rw [hC₁_eq, isHomogeneousRelRainbow_iff, orbitalRelSet_def]
    refine ⟨Quotient.mk (MulAction.orbitRel H (Ω₁ × Ω₁)) (⟨ω₀, MulAction.mem_orbit_self ω₀⟩,
      ⟨ω₀, MulAction.mem_orbit_self ω₀⟩), ?_⟩
    ext ⟨u, v⟩
    simp only [MulAction.orbitRel.Quotient.mem_orbit, mem_fullDiagRel_iff]
    constructor
    · intro horb
      obtain ⟨h, hh⟩ := Quotient.exact horb
      have hu : h • ω₀ = u.1 := congrArg (fun z : Ω₁ ↦ z.1) (congrArg Prod.fst hh)
      have hv : h • ω₀ = v.1 := congrArg (fun z : Ω₁ ↦ z.1) (congrArg Prod.snd hh)
      exact Subtype.ext (hu.symm.trans hv)
    · rintro rfl
      obtain ⟨h, hh⟩ := u.2
      exact Quotient.sound ⟨h, Prod.ext (Subtype.ext hh) (Subtype.ext hh)⟩
  let _ : Fintype (Quotient (MulAction.orbitRel H Ω)) := Fintype.ofFinite _
  let eK : Quotient (MulAction.orbitRel H Ω) ≃ Fin k :=
    Fintype.equivFinOfCardEq
      (Nat.card_eq_fintype_card (α := Quotient (MulAction.orbitRel H Ω))).symm
  let rep : Fin k → Ω := fun i ↦ (eK.symm i).out
  have hrep_q : ∀ i : Fin k, Quotient.mk (MulAction.orbitRel H Ω) (rep i) = eK.symm i :=
    fun i ↦ Quotient.out_eq (eK.symm i)
  have hω₁_ex : ∀ α : Ω₁, ∃ h : H, h • ω₀ = α.1 := fun α ↦ α.2
  let hOf : Ω₁ → H := fun α ↦ Classical.choose (hω₁_ex α)
  have hhOf : ∀ α : Ω₁, (hOf α) • ω₀ = α.1 := fun α ↦ Classical.choose_spec (hω₁_ex α)
  have hOf_unique : ∀ (α : Ω₁) (h : H), h • ω₀ = α.1 → h = hOf α := fun α h hh ↦ by
    have h1 : ((hOf α)⁻¹ * h) • ω₀ = ω₀ := by
      rw [mul_smul, hh, inv_smul_eq_iff]
      exact (hhOf α).symm
    exact (eq_of_inv_mul_eq_one (hsemi _ ω₀ h1)).symm
  have hrep_ex :
      ∀ x : Ω, ∃ h : H, h • rep (eK (Quotient.mk (MulAction.orbitRel H Ω) x)) = x := by
    intro x
    have hq : Quotient.mk (MulAction.orbitRel H Ω)
        (rep (eK (Quotient.mk (MulAction.orbitRel H Ω) x))) =
        Quotient.mk (MulAction.orbitRel H Ω) x := by
      rw [hrep_q, eK.symm_apply_apply]
    exact Quotient.exact hq.symm
  let gOf : Ω → H := fun x ↦ Classical.choose (hrep_ex x)
  have hgOf : ∀ x : Ω,
      (gOf x) • rep (eK (Quotient.mk (MulAction.orbitRel H Ω) x)) = x :=
    fun x ↦ Classical.choose_spec (hrep_ex x)
  let f : Ω ≃ Ω₁ × Fin k :=
    { toFun := fun x ↦
        (⟨(gOf x) • ω₀, ⟨gOf x, rfl⟩⟩,
          eK (Quotient.mk (MulAction.orbitRel H Ω) x))
      invFun := fun ⟨α, i⟩ ↦ (hOf α) • rep i
      left_inv := fun x ↦ by
        dsimp only
        have h1 : hOf ⟨(gOf x) • ω₀, ⟨gOf x, rfl⟩⟩ = gOf x :=
          (hOf_unique _ (gOf x) rfl).symm
        rw [h1, hgOf x]
      right_inv := fun ⟨α, i⟩ ↦ by
        dsimp only
        have hq : Quotient.mk (MulAction.orbitRel H Ω) ((hOf α) • rep i) = eK.symm i := by
          rw [← hrep_q i]
          exact Quotient.sound ⟨hOf α, rfl⟩
        have hi : eK (Quotient.mk (MulAction.orbitRel H Ω) ((hOf α) • rep i)) = i := by
          rw [hq, eK.apply_symm_apply]
        have hg : gOf ((hOf α) • rep i) = hOf α := by
          have heq1 := hgOf ((hOf α) • rep i)
          rw [hi] at heq1
          have h1 : ((hOf α)⁻¹ * gOf ((hOf α) • rep i)) • rep i = rep i := by
            rw [mul_smul, heq1, inv_smul_smul]
          exact (eq_of_inv_mul_eq_one (hsemi _ (rep i) h1)).symm
        refine Prod.ext (Subtype.ext ?_) hi
        change (gOf ((hOf α) • rep i)) • ω₀ = α.1
        rw [hg, hhOf α] }
  have hf_map : (fun s ↦ Prod.map f f '' s) '' C =
      relTensorSet (restrictRelSet Ω₁ C) (discreteRelRainbow (Fin k)) := by
    have himg_orb : ∀ (a b : Ω₁) (i j : Fin k),
        Prod.map f f '' MulAction.orbitRel.Quotient.orbit
          (Quotient.mk (MulAction.orbitRel H (Ω × Ω)) (f.symm (a, i), f.symm (b, j))) =
        relTensor (MulAction.orbitRel.Quotient.orbit
          (Quotient.mk (MulAction.orbitRel H (Ω₁ × Ω₁)) (a, b))) {((i, j) : Fin k × Fin k)} := by
      intro a b i j
      ext ⟨⟨a', i'⟩, ⟨b', j'⟩⟩
      simp only [mem_relTensor_iff, Set.mem_singleton_iff, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨x, y⟩, hxy_orb, hfxy⟩
        obtain ⟨h, hxy⟩ := Quotient.exact (MulAction.orbitRel.Quotient.mem_orbit.mp hxy_orb)
        obtain ⟨hfx, hfy⟩ := Prod.mk.inj hfxy
        have hx : x = f.symm (a', i') := f.eq_symm_apply.mpr hfx
        have hy : y = f.symm (b', j') := f.eq_symm_apply.mpr hfy
        rw [hx, hy] at hxy
        have h1 : h • (hOf a • rep i) = hOf a' • rep i' := congrArg Prod.fst hxy
        have h2 : h • (hOf b • rep j) = hOf b' • rep j' := congrArg Prod.snd hxy
        have hqi : eK.symm i' = eK.symm i := by
          rw [← hrep_q i, ← hrep_q i']
          exact Quotient.sound ⟨(hOf a')⁻¹ * (h * hOf a), by
            dsimp only
            rw [mul_smul, mul_smul, h1, inv_smul_smul]⟩
        have hqj : eK.symm j' = eK.symm j := by
          rw [← hrep_q j, ← hrep_q j']
          exact Quotient.sound ⟨(hOf b')⁻¹ * (h * hOf b), by
            dsimp only
            rw [mul_smul, mul_smul, h2, inv_smul_smul]⟩
        obtain rfl : i' = i := eK.symm.injective hqi
        obtain rfl : j' = j := eK.symm.injective hqj
        have ha_eq : h * hOf a = hOf a' := by
          have hs1 : ((hOf a')⁻¹ * (h * hOf a)) • rep i' = rep i' := by
            rw [mul_smul, mul_smul, h1, inv_smul_smul]
          exact (eq_of_inv_mul_eq_one (hsemi _ (rep i') hs1)).symm
        have hb_eq : h * hOf b = hOf b' := by
          have hs2 : ((hOf b')⁻¹ * (h * hOf b)) • rep j' = rep j' := by
            rw [mul_smul, mul_smul, h2, inv_smul_smul]
          exact (eq_of_inv_mul_eq_one (hsemi _ (rep j') hs2)).symm
        refine ⟨MulAction.orbitRel.Quotient.mem_orbit.mpr
            (Quotient.sound ⟨h, Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩),
          rfl, rfl⟩
        · change h • a.1 = a'.1
          rw [← hhOf a, ← hhOf a', ← ha_eq, mul_smul]
        · change h • b.1 = b'.1
          rw [← hhOf b, ← hhOf b', ← hb_eq, mul_smul]
      · rintro ⟨hab_orb, hi', hj'⟩
        obtain ⟨h, hab⟩ := Quotient.exact (MulAction.orbitRel.Quotient.mem_orbit.mp hab_orb)
        have ha1 : h • a.1 = a'.1 := congrArg (fun z : Ω₁ ↦ z.1) (congrArg Prod.fst hab)
        have hb1 : h • b.1 = b'.1 := congrArg (fun z : Ω₁ ↦ z.1) (congrArg Prod.snd hab)
        have ha_eq : h * hOf a = hOf a' := hOf_unique a' (h * hOf a) (by rw [mul_smul, hhOf a, ha1])
        have hb_eq : h * hOf b = hOf b' := hOf_unique b' (h * hOf b) (by rw [mul_smul, hhOf b, hb1])
        refine ⟨(f.symm (a', i'), f.symm (b', j')),
          MulAction.orbitRel.Quotient.mem_orbit.mpr (Quotient.sound ⟨h, Prod.ext ?_ ?_⟩),
          Prod.ext (f.apply_symm_apply _) (f.apply_symm_apply _)⟩
        · change h • (hOf a • rep i) = hOf a' • rep i'
          rw [← mul_smul, ha_eq, hi']
        · change h • (hOf b • rep j) = hOf b' • rep j'
          rw [← mul_smul, hb_eq, hj']
    rw [hC₁_eq]
    ext t
    simp only [Set.mem_image, orbitalRelSet_def, Set.mem_range, mem_relTensorSet_iff,
      mem_discreteRelRainbow_iff, C]
    constructor
    · rintro ⟨_, ⟨ω, rfl⟩, rfl⟩
      refine Quotient.inductionOn ω fun ⟨x, y⟩ ↦ ?_
      rcases hx : f x with ⟨a, i⟩
      rcases hy : f y with ⟨b, j⟩
      have hx' : x = f.symm (a, i) := f.eq_symm_apply.mpr hx
      have hy' : y = f.symm (b, j) := f.eq_symm_apply.mpr hy
      refine ⟨MulAction.orbitRel.Quotient.orbit
          (Quotient.mk (MulAction.orbitRel H (Ω₁ × Ω₁)) (a, b)),
        ⟨Quotient.mk (MulAction.orbitRel H (Ω₁ × Ω₁)) (a, b), rfl⟩,
        {((i, j) : Fin k × Fin k)}, ⟨(i, j), rfl⟩, ?_⟩
      rw [hx', hy', himg_orb]
    · rintro ⟨_, ⟨ω₁, rfl⟩, _, ⟨⟨i, j⟩, rfl⟩, rfl⟩
      refine Quotient.inductionOn ω₁ fun ⟨a, b⟩ ↦ ?_
      refine ⟨MulAction.orbitRel.Quotient.orbit
          (Quotient.mk (MulAction.orbitRel H (Ω × Ω)) (f.symm (a, i), f.symm (b, j))),
        ⟨Quotient.mk (MulAction.orbitRel H (Ω × Ω)) (f.symm (a, i), f.symm (b, j)), rfl⟩,
        himg_orb a b i j⟩
  exact ⟨hC₁_cfg, hC₁_hom, hC₁_thin, ⟨{ toEquiv := f, image_eq' := hf_map }⟩⟩

end TensorDecomposition

end Papers.arxiv_2509_04068
