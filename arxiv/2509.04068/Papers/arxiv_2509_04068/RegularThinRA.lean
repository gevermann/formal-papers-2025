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
public import PaperLib.Algebra.Loop.CheinDecomposition
public import PaperLib.Algebra.Loop.CheinLoop
public import PaperLib.Algebra.Loop.CheinRALoop
public import PaperLib.Algebra.Loop.HalfHom
public import PaperLib.Algebra.Loop.MoufangAssociativity
public import PaperLib.Algebra.Loop.RingAlternative
public import PaperLib.Combinatorics.AssociationScheme.JordanConfig
public import PaperLib.Combinatorics.AssociationScheme.Rainbow
public import PaperLib.Combinatorics.AssociationScheme.RainbowFusion
public import PaperLib.Combinatorics.AssociationScheme.RelCoherentConfig
public import Papers.arxiv_2509_04068.RegularThinLoop
public import Papers.arxiv_2509_04068.RegularThinRAIso

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.SpecificGroups.KleinFour

/-!
# Section 3.2.2–3.2.3: Ring-Alternative Loops, Isomorphisms, and Chein–JLM Structure

Formalizes the remainder of Section 3.2 of Muzychuk–Pech–Woldar (*Classification of thin Jordan
schemes*, arXiv:2509.04068):

* Section 3.2.2 (`thm_L691`, `thm_L697`, `thm_L697_pointed`, `prop_L736`):
  Chein–Goodaire's intrinsic criterion for RA-loops, the one-to-one correspondence between regular
  thin Jordan schemes and finite RA-loops, and the isomorphism criterion for RA-loop Jordan
  schemes via half-isomorphisms (using `RegularThinRAIso` to show that two half-isomorphic finite
  RA-loops are multiplicatively isomorphic).
* Section 3.2.3 (`thm_L788_const`, `thm_L788_nonassoc`, `thm_L788_prod_twoGroup`, `prop_L792`):
  Chein's loop construction $L(G, *, g_0)$, the Jespers–Leal–Milies structure theorem for
  nonassociative RA-loops (with the sharp nonassociativity hypothesis repaired; see
  `ErrataWitnesses` and `README.md`), primary $2$-group direct-product splitting, and properties
  of the central-flip anti-automorphism, center, and nuclei of $L(G, *, g_0)$.
-/

public section

open scoped Matrix commutatorElement
open AssociationScheme

namespace Papers.arxiv_2509_04068

universe u v

/-! ### Section 3.2.2: Chein–Goodaire Theorem and Regular Thin Jordan Schemes -/

section RALoopEquivalence

/-- Every RA-loop is a Moufang loop (Section 3.2.2, L690). -/
theorem raLoop_isMoufang {S : Type*} [Loop S] (hRA : Loop.IsRALoop S) : Loop.IsMoufang S :=
  hRA.isMoufang

/-- There exists a finite Moufang loop that is not an RA-loop (Section 3.2.2, L690). -/
theorem exists_moufang_not_raLoop :
    ∃ (S : Type) (_ : Loop S) (_ : Finite S), Loop.IsMoufang S ∧ ¬ Loop.IsRALoop S := by
  obtain ⟨S, instL, instF, hM, hnot⟩ := Loop.exists_fintype_isMoufang_and_not_isRALoop
  exact ⟨S, instL, Finite.of_fintype S, hM, hnot⟩

/-- **Theorem (L691, general form)**: Chein–Goodaire's intrinsic characterization of RA-loops. -/
theorem thm_L691_general {S : Type*} [Loop S] :
    Loop.IsRALoop S ↔
      (∀ u v w : S, Loop.Associates u v w →
        Loop.Associates u w v ∧ Loop.Associates v u w ∧ Loop.Associates v w u ∧
          Loop.Associates w u v ∧ Loop.Associates w v u) ∧
      (∀ u v w : S, ¬ Loop.Associates u v w →
        (u * v) * w = u * (w * v) ∧ (u * v) * w = v * (u * w)) :=
  Loop.isRALoop_iff_cheinGoodaire

/-- **Theorem (L691)** (`RA`): Chein–Goodaire's characterization for nonassociative loops. -/
theorem thm_L691 {S : Type*} [Loop S]
    (hna : ¬ ∀ u v w : S, (u * v) * w = u * (v * w)) :
    Loop.IsRALoop S ↔
      (∃ u v w : S, ¬ Loop.Associates u v w) ∧
      (∀ u v w : S, Loop.Associates u v w →
        Loop.Associates u w v ∧ Loop.Associates v u w ∧ Loop.Associates v w u ∧
          Loop.Associates w u v ∧ Loop.Associates w v u) ∧
      (∀ u v w : S, ¬ Loop.Associates u v w →
        (u * v) * w = u * (w * v) ∧ (u * v) * w = v * (u * w)) :=
  Loop.isRALoop_iff_cheinGoodaire_of_not_mul_assoc hna

private lemma isRelRainbow_hatRelSet_of_hasInverseProperty {S : Type*} [Loop S]
    (hip : Loop.HasInverseProperty S) : IsRelRainbow (hatRelSet S) := by
  have h2s := hip.hasTwoSidedInverses
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s hs
    obtain ⟨a, rfl⟩ := mem_hatRelSet_iff.mp hs
    exact ⟨(1, a), mem_hatRel_iff.mpr (mul_one a)⟩
  · intro x y
    refine ⟨hatRel (Quasigroup.rdiv y x),
      ⟨mem_hatRelSet_iff.mpr ⟨_, rfl⟩, mem_hatRel_iff.mpr ?_⟩, ?_⟩
    · exact Quasigroup.rdiv_mul_cancel y x
    · rintro s ⟨hs, hmem⟩
      obtain ⟨b, rfl⟩ := mem_hatRelSet_iff.mp hs
      exact congrArg hatRel
        (Quasigroup.mul_right_cancel ((mem_hatRel_iff.mp hmem).trans
          (Quasigroup.rdiv_mul_cancel y x).symm))
  · refine ⟨{fullDiagRel S}, ?_, Set.sUnion_singleton _⟩
    rintro _ rfl
    refine mem_hatRelSet_iff.mpr ⟨1, ?_⟩
    ext ⟨x, y⟩
    simp [mem_hatRel_iff, mem_fullDiagRel_iff]
  · intro s hs
    obtain ⟨a, rfl⟩ := mem_hatRelSet_iff.mp hs
    refine mem_hatRelSet_iff.mpr ⟨Loop.leftInv a, ?_⟩
    ext ⟨x, y⟩
    simp only [mem_hatRel_iff, mem_relTranspose_iff]
    constructor
    · intro hay
      have h1 := hip.1 (Loop.leftInv a) x
      rw [hip.leftInv_leftInv, hay] at h1
      exact h1
    · intro hlx
      have h1 := hip.1 a y
      rwa [hlx] at h1

lemma isRegular_isThin_hatRelSet {S : Type*} [Loop S] :
    IsRegularRelRainbow (hatRelSet S) ∧ IsThinRelRainbow (hatRelSet S) := by
  refine ⟨?_, ?_⟩
  · intro s hs
    obtain ⟨a, rfl⟩ := mem_hatRelSet_iff.mp hs
    refine ⟨1, fun x ↦ ?_⟩
    have hnb : relNbhd (hatRel a) x = {a * x} := by
      ext y
      simp only [mem_relNbhd_iff, mem_hatRel_iff, Set.mem_singleton_iff, eq_comm]
    rw [hnb, Set.ncard_singleton]
  · intro s hs x
    obtain ⟨a, rfl⟩ := mem_hatRelSet_iff.mp hs
    refine ⟨fun y₁ hy₁ y₂ hy₂ ↦ ?_, fun y₁ hy₁ y₂ hy₂ ↦ ?_⟩
    · exact (mem_hatRel_iff.mp hy₁).symm.trans (mem_hatRel_iff.mp hy₂)
    · exact Quasigroup.mul_left_cancel ((mem_hatRel_iff.mp hy₁).trans (mem_hatRel_iff.mp hy₂).symm)

private lemma hatRel_fullDiagRel {S : Type*} [Loop S] :
    hatRel (1 : S) = fullDiagRel S := by
  ext ⟨x, y⟩
  simp [mem_hatRel_iff, mem_fullDiagRel_iff]

private lemma relAdjMatrix_hatRel_mul_apply' {S : Type*} [Mul S] [Fintype S] [DecidableEq S]
    (a b x y : S) :
    (relAdjMatrix ℂ (hatRel a) * relAdjMatrix ℂ (hatRel b)) x y =
      if b * (a * x) = y then (1 : ℂ) else 0 := by
  rw [Matrix.mul_apply]
  have hsum : ∑ z : S, relAdjMatrix ℂ (hatRel a) x z * relAdjMatrix ℂ (hatRel b) z y =
      relAdjMatrix ℂ (hatRel a) x (a * x) * relAdjMatrix ℂ (hatRel b) (a * x) y := by
    refine Finset.sum_eq_single (a * x) (fun z _ hz ↦ ?_)
      (fun h ↦ False.elim (h (Finset.mem_univ _)))
    rw [relAdjMatrix_apply_of_notMem fun hm ↦ hz (mem_hatRel_iff.mp hm).symm, zero_mul]
  rw [hsum, relAdjMatrix_apply_of_mem (mem_hatRel_iff.mpr rfl), one_mul]
  by_cases h : b * (a * x) = y
  · simp [h, relAdjMatrix_apply_of_mem]
  · simp [h, relAdjMatrix_apply_of_notMem]

private lemma relComp_hatRel_union_comm_of_isRALoop {S : Type*} [Loop S]
    (hRA : Loop.IsRALoop S) (a b : S) :
    relComp (hatRel b) (hatRel a) ∪ relComp (hatRel a) (hatRel b) =
      hatRel (a * b) ∪ hatRel (b * a) := by
  ext ⟨x, y⟩
  simp only [Set.mem_union, mem_relComp_iff, mem_hatRel_iff]
  have hrel : ∀ p q : S, (∃ z : S, p * x = z ∧ q * z = y) ↔ q * (p * x) = y := fun p q ↦
    ⟨fun ⟨z, hz1, hz2⟩ ↦ by rw [← hz2, ← hz1], fun h ↦ ⟨p * x, rfl, h⟩⟩
  rw [hrel b a, hrel a b]
  by_cases hass : Loop.Associates a b x
  · have hperm := hRA.associates_perm hass
    rw [Loop.associates_iff] at hass
    have hba := (Loop.associates_iff _ _ _).mp hperm.2.1
    rw [hass, hba]
  · have hnbax : ¬ Loop.Associates b a x := fun h ↦ hass (hRA.associates_perm h).2.1
    have h1 := (hRA.mul_eq_of_not_associates hass).2
    have h2 := (hRA.mul_eq_of_not_associates hnbax).2
    rw [h1, h2]
    exact or_comm

/-- Forward part of **Theorem (L697)** in pointed form: if $(\Omega, S)$ is a finite regular thin
Jordan scheme and $\omega_0 \in \Omega$, then the pointed loop $(S, \diamond)$ at $\omega_0$ is
an RA-loop. -/
theorem thm_L697_pointed {Ω : Type*} [Finite Ω] {S : Set (Set (Ω × Ω))}
    (hJ : IsThinRelJordanScheme S) (hreg : IsRegularRelRainbow S) (ω₀ : Ω) :
    let _ := pointedLoop hJ hreg ω₀
    Loop.IsRALoop S := by
  dsimp only
  let _ := pointedLoop hJ hreg ω₀
  have hM := prop_L652 hJ hreg ω₀
  have hip := hM.hasInverseProperty
  rw [Loop.isRALoop_iff_cheinGoodaire]
  refine ⟨fun u v w huvw ↦ ?_, fun u v w hnot ↦ ?_⟩
  · have hu : u ∈ Loop.subloopClosure ({u, v, w} : Set S) :=
      Loop.subset_subloopClosure _ (Or.inl rfl)
    have hv : v ∈ Loop.subloopClosure ({u, v, w} : Set S) :=
      Loop.subset_subloopClosure _ (Or.inr (Or.inl rfl))
    have hw : w ∈ Loop.subloopClosure ({u, v, w} : Set S) :=
      Loop.subset_subloopClosure _ (Or.inr (Or.inr rfl))
    exact ⟨hM.associates_subloopClosure huvw hu hw hv,
      hM.associates_subloopClosure huvw hv hu hw,
      hM.associates_subloopClosure huvw hv hw hu,
      hM.associates_subloopClosure huvw hw hu hv,
      hM.associates_subloopClosure huvw hw hv hu⟩
  · have h2 : (u * v) * w = v * (u * w) := by
      rcases eq_jordan_mul_and_c_assoc hJ hreg ω₀ u v w with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact absurd h1.symm hnot
      · exact h2.symm
    have hinv_not : ¬ Loop.Associates (Loop.leftInv w) (Loop.leftInv v) (Loop.leftInv u) := by
      intro hok
      have hrev := hM.associates_rev_inv hok
      rw [hip.leftInv_leftInv, hip.leftInv_leftInv, hip.leftInv_leftInv] at hrev
      exact hnot hrev
    have hinv_eq : Loop.leftInv w * (Loop.leftInv v * Loop.leftInv u) =
        (Loop.leftInv v * Loop.leftInv w) * Loop.leftInv u := by
      rcases eq_jordan_mul_and_c_assoc hJ hreg ω₀
          (Loop.leftInv w) (Loop.leftInv v) (Loop.leftInv u) with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact absurd h1.symm hinv_not
      · exact h1
    have h1 : (u * v) * w = u * (w * v) := by
      have hcon := congrArg Loop.leftInv hinv_eq
      rw [hip.leftInv_mul_rev, hip.leftInv_mul_rev, hip.leftInv_leftInv,
        hip.leftInv_mul_rev, hip.leftInv_mul_rev,
        hip.leftInv_leftInv, hip.leftInv_leftInv, hip.leftInv_leftInv] at hcon
      exact hcon
    exact ⟨h1, h2⟩

/-- Left-multiplication rainbow equivalence `S ≃* pointedLoop` on `hatRelSet S`. -/
private noncomputable def hatRelMulEquivPointed {S : Type*} [Loop S] [Finite S]
    (hJ : IsThinRelJordanScheme (hatRelSet S)) :
    let hreg := isRegular_isThin_hatRelSet (S := S).1
    let _ := pointedLoop hJ hreg (1 : S)
    S ≃* hatRelSet S :=
  let hreg := isRegular_isThin_hatRelSet (S := S).1
  let _ := pointedLoop hJ hreg (1 : S)
  have hperm : ∀ a x : S,
      pointedRelPerm hJ hreg ⟨hatRel a, mem_hatRelSet_iff.mpr ⟨a, rfl⟩⟩ x = a * x :=
    fun a x ↦ (mem_iff_pointedRelPerm hJ hreg
      ⟨hatRel a, mem_hatRelSet_iff.mpr ⟨a, rfl⟩⟩).mp (mem_hatRel_iff.mpr rfl)
  { toFun := fun a ↦ ⟨hatRel a, mem_hatRelSet_iff.mpr ⟨a, rfl⟩⟩
    invFun := fun s ↦ pointedRelPerm hJ hreg s (1 : S)
    left_inv := fun a ↦ by dsimp only; rw [hperm, mul_one]
    right_inv := fun s ↦ by
      dsimp only
      obtain ⟨a, ha⟩ := mem_hatRelSet_iff.mp s.2
      apply Subtype.ext
      have hs : s = ⟨hatRel a, mem_hatRelSet_iff.mpr ⟨a, rfl⟩⟩ := Subtype.ext ha.symm
      rw [hs, hperm, mul_one]
    map_mul' := fun a b ↦ by
      refine pointedRelPerm_eq_of_apply_eq hJ hreg (x := (1 : S)) ?_
      rw [pointedLoop_mul_apply, hperm, hperm, hperm, mul_one, mul_one] }

/-- **Theorem (L697)** (`main`): For a finite loop $(S, \diamond)$, the left-multiplication
permutations $\{\ell_a\}_{a \in S}$ form a thin Jordan scheme if and only if $(S, \diamond)$ is an
RA-loop. -/
theorem thm_L697 {S : Type*} [Loop S] [Finite S] :
    IsThinRelJordanScheme (hatRelSet S) ↔ Loop.IsRALoop S := by
  classical
  cases nonempty_fintype S
  constructor
  · intro hJ
    let _ := pointedLoop hJ isRegular_isThin_hatRelSet.1 (1 : S)
    have hL := thm_L697_pointed hJ isRegular_isThin_hatRelSet.1 (1 : S)
    exact (Loop.MulEquiv.isRALoop_iff (hatRelMulEquivPointed hJ)).mpr hL
  · intro hRA
    have hM := hRA.isMoufang
    have hRain := isRelRainbow_hatRelSet_of_hasInverseProperty hM.hasInverseProperty
    have hHom : IsHomogeneousRelRainbow (hatRelSet S) :=
      isHomogeneousRelRainbow_iff.mpr
        (hatRel_fullDiagRel (S := S) ▸ mem_hatRelSet_iff.mpr ⟨1, rfl⟩)
    have hThin : IsThinRelRainbow (hatRelSet S) := isRegular_isThin_hatRelSet.2
    have hJC : IsRelJordanConfig (hatRelSet S) := by
      rw [isRelJordanConfig_iff_jordanMul_mem_of_charZero ℂ hRain]
      intro s hs r hr
      obtain ⟨a, rfl⟩ := mem_hatRelSet_iff.mp hs
      obtain ⟨b, rfl⟩ := mem_hatRelSet_iff.mp hr
      have hmat : relAdjMatrix ℂ (hatRel a) * relAdjMatrix ℂ (hatRel b) +
          relAdjMatrix ℂ (hatRel b) * relAdjMatrix ℂ (hatRel a) =
          relAdjMatrix ℂ (hatRel (a * b)) + relAdjMatrix ℂ (hatRel (b * a)) := by
        ext c d
        simp only [Matrix.add_apply, relAdjMatrix_hatRel_mul_apply']
        have hpair : (a * (b * c) = (a * b) * c ∧ b * (a * c) = (b * a) * c) ∨
            (a * (b * c) = (b * a) * c ∧ b * (a * c) = (a * b) * c) := by
          by_cases hass : Loop.Associates a b c
          · have hperm := hRA.associates_perm hass
            exact Or.inl ⟨(Loop.associates_iff _ _ _).mp hass |>.symm,
              (Loop.associates_iff _ _ _).mp hperm.2.1 |>.symm⟩
          · have hnbac : ¬ Loop.Associates b a c := fun h ↦ hass (hRA.associates_perm h).2.1
            exact Or.inr ⟨(hRA.mul_eq_of_not_associates hnbac).2.symm,
              (hRA.mul_eq_of_not_associates hass).2.symm⟩
        rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have e1 : relAdjMatrix ℂ (hatRel (a * b)) c d =
              if a * (b * c) = d then (1 : ℂ) else 0 := by
            by_cases hd : a * (b * c) = d
            · simp only [hd, ↓reduceIte]
              exact relAdjMatrix_apply_of_mem (mem_hatRel_iff.mpr (h1.symm.trans hd))
            · simp only [hd, ↓reduceIte]
              exact relAdjMatrix_apply_of_notMem fun hm ↦ hd (h1.trans (mem_hatRel_iff.mp hm))
          have e2 : relAdjMatrix ℂ (hatRel (b * a)) c d =
              if b * (a * c) = d then (1 : ℂ) else 0 := by
            by_cases hd : b * (a * c) = d
            · simp only [hd, ↓reduceIte]
              exact relAdjMatrix_apply_of_mem (mem_hatRel_iff.mpr (h2.symm.trans hd))
            · simp only [hd, ↓reduceIte]
              exact relAdjMatrix_apply_of_notMem fun hm ↦ hd (h2.trans (mem_hatRel_iff.mp hm))
          rw [e1, e2, add_comm]
        · have e1 : relAdjMatrix ℂ (hatRel (a * b)) c d =
              if b * (a * c) = d then (1 : ℂ) else 0 := by
            by_cases hd : b * (a * c) = d
            · simp only [hd, ↓reduceIte]
              exact relAdjMatrix_apply_of_mem (mem_hatRel_iff.mpr (h2.symm.trans hd))
            · simp only [hd, ↓reduceIte]
              exact relAdjMatrix_apply_of_notMem fun hm ↦ hd (h2.trans (mem_hatRel_iff.mp hm))
          have e2 : relAdjMatrix ℂ (hatRel (b * a)) c d =
              if a * (b * c) = d then (1 : ℂ) else 0 := by
            by_cases hd : a * (b * c) = d
            · simp only [hd, ↓reduceIte]
              exact relAdjMatrix_apply_of_mem (mem_hatRel_iff.mpr (h1.symm.trans hd))
            · simp only [hd, ↓reduceIte]
              exact relAdjMatrix_apply_of_notMem fun hm ↦ hd (h1.trans (mem_hatRel_iff.mp hm))
          rw [e1, e2]
      have hj : jordanMul (relAdjMatrix ℂ (hatRel a)) (relAdjMatrix ℂ (hatRel b)) =
          (2 : ℂ)⁻¹ • (relAdjMatrix ℂ (hatRel (a * b)) + relAdjMatrix ℂ (hatRel (b * a))) := by
        rw [← hmat, ← two_smul_jordanMul, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]
      rw [hj]
      exact (rainbowAlgebra ℂ hRain).smul_mem _ ((rainbowAlgebra ℂ hRain).add_mem
        (relAdjMatrix_mem_rainbowAlgebra ℂ hRain (mem_hatRelSet_iff.mpr ⟨a * b, rfl⟩))
        (relAdjMatrix_mem_rainbowAlgebra ℂ hRain (mem_hatRelSet_iff.mpr ⟨b * a, rfl⟩)))
    exact ⟨⟨hJC, hHom⟩, hThin⟩

/-- **Proposition (L736)** (`iso`): Given RA-loops $(L, \diamond)$ and $(L', \diamond')$, their
corresponding Jordan schemes $(L, \{\ell_a\}_{a \in L})$ and $(L', \{\ell'_a\}_{a \in L'})$ are
combinatorially isomorphic iff $L$ and $L'$ are half-isomorphic (equivalently, multiplicatively
isomorphic). -/
theorem prop_L736 {L L' : Type*} [Loop L] [Loop L']
    (hRA : Loop.IsRALoop L) (hRA' : Loop.IsRALoop L') :
    Nonempty (RelRainbowIso (hatRelSet L) (hatRelSet L')) ↔ Nonempty (HalfMulEquiv L L') := by
  constructor
  · rintro ⟨f⟩
    have hex_b : ∀ a : L, ∃ b : L', Prod.map f.toEquiv f.toEquiv '' hatRel a = hatRel b := by
      intro a
      have hm : Prod.map f.toEquiv f.toEquiv '' hatRel a ∈ hatRelSet L' :=
        f.map_mem_iff.mpr (mem_hatRelSet_iff.mpr ⟨a, rfl⟩)
      obtain ⟨b, hb⟩ := mem_hatRelSet_iff.mp hm
      exact ⟨b, hb.symm⟩
    let φ : L → L' := fun a ↦ Classical.choose (hex_b a)
    have hφ_spec : ∀ a : L, Prod.map f.toEquiv f.toEquiv '' hatRel a = hatRel (φ a) :=
      fun a ↦ Classical.choose_spec (hex_b a)
    have hφ_bij : Function.Bijective φ := by
      refine ⟨fun a₁ a₂ h ↦ ?_, fun b ↦ ?_⟩
      · have him : Prod.map f.toEquiv f.toEquiv '' hatRel a₁ =
            Prod.map f.toEquiv f.toEquiv '' hatRel a₂ := by
          rw [hφ_spec a₁, hφ_spec a₂, h]
        have hrel : hatRel a₁ = hatRel a₂ := by
          have hinj : Function.Injective (Prod.map f.toEquiv f.toEquiv) :=
            f.toEquiv.injective.prodMap f.toEquiv.injective
          ext p
          rw [← hinj.mem_set_image, him, hinj.mem_set_image]
        exact hatRel_injective hrel
      · have hm : hatRel b ∈ (fun s ↦ Prod.map f.toEquiv f.toEquiv '' s) '' hatRelSet L :=
          f.image_eq'.symm ▸ (mem_hatRelSet_iff.mpr ⟨b, rfl⟩)
        obtain ⟨_, hs, hab⟩ := hm
        obtain ⟨a, rfl⟩ := mem_hatRelSet_iff.mp hs
        exact ⟨a, hatRel_injective ((hφ_spec a).symm.trans hab)⟩
    have hhalf : IsHalfHom φ := by
      intro a b
      have hcomp_img : ∀ r₁ r₂ : Set (L × L),
          Prod.map f.toEquiv f.toEquiv '' relComp r₁ r₂ =
            relComp (Prod.map f.toEquiv f.toEquiv '' r₁) (Prod.map f.toEquiv f.toEquiv '' r₂) := by
        intro r₁ r₂
        ext ⟨u, v⟩
        simp only [Set.mem_image, Prod.exists, Prod.map_apply, Prod.mk.injEq, mem_relComp_iff]
        constructor
        · rintro ⟨x, y, ⟨z, hxz, hzy⟩, rfl, rfl⟩
          exact ⟨f.toEquiv z, ⟨x, z, hxz, rfl, rfl⟩, ⟨z, y, hzy, rfl, rfl⟩⟩
        · rintro ⟨w, ⟨x, z₁, hx, hx1, hz1⟩, ⟨z₂, y, hy, hz2, hy2⟩⟩
          obtain rfl : z₁ = f.toEquiv.symm w := f.toEquiv.eq_symm_apply.mpr hz1
          obtain rfl : z₂ = f.toEquiv.symm w := f.toEquiv.eq_symm_apply.mpr hz2
          exact ⟨x, y, ⟨f.toEquiv.symm w, hx, hy⟩, hx1, hy2⟩
      have heq_img := congrArg (fun s : Set (L × L) ↦ Prod.map f.toEquiv f.toEquiv '' s)
        (relComp_hatRel_union_comm_of_isRALoop hRA a b)
      rw [Set.image_union, Set.image_union, hcomp_img, hcomp_img, hφ_spec a, hφ_spec b,
        hφ_spec (a * b), hφ_spec (b * a), relComp_hatRel_union_comm_of_isRALoop hRA' (φ a) (φ b)]
        at heq_img
      have h1 : ((1 : L'), φ (a * b)) ∈ hatRel (φ (a * b)) ∪ hatRel (φ (b * a)) :=
        Or.inl (mem_hatRel_iff.mpr (mul_one _))
      rw [← heq_img] at h1
      rcases h1 with h | h
      · left; simpa [mem_hatRel_iff, mul_one, eq_comm] using h
      · right; simpa [mem_hatRel_iff, mul_one, eq_comm] using h
    exact ⟨HalfMulEquiv.ofIsHalfIso ⟨hφ_bij, hhalf⟩⟩
  · rintro ⟨e⟩
    obtain ⟨ψ⟩ := halfMulEquiv_raLoop_exists_mulEquiv hRA hRA' e
    refine ⟨ψ.toEquiv, ?_⟩
    have himg : ∀ a : L, Prod.map ψ.toEquiv ψ.toEquiv '' hatRel a = hatRel (ψ a) := by
      intro a
      ext ⟨u, v⟩
      constructor
      · rintro ⟨⟨x, y⟩, hxy, hEq⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
        refine mem_hatRel_iff.mpr ?_
        change ψ a * ψ x = ψ y
        rw [← map_mul, mem_hatRel_iff.mp hxy]
      · intro huv
        refine ⟨(ψ.symm u, ψ.symm v), mem_hatRel_iff.mpr ?_,
          Prod.ext (ψ.apply_symm_apply u) (ψ.apply_symm_apply v)⟩
        apply ψ.injective
        rw [map_mul, ψ.apply_symm_apply, ψ.apply_symm_apply]
        exact mem_hatRel_iff.mp huv
    ext t
    simp only [Set.mem_image, mem_hatRelSet_iff]
    constructor
    · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
      exact ⟨ψ a, (himg a).symm⟩
    · rintro ⟨b, rfl⟩
      exact ⟨hatRel (ψ.symm b), ⟨ψ.symm b, rfl⟩, by rw [himg, ψ.apply_symm_apply]⟩

end RALoopEquivalence

/-! ### Section 3.2.3: Chein–Jespers–Leal–Milies Classification and `L(G, *, g₀)` Properties -/

section CheinClassification

/-- **Theorem (L788, constructive direction)**: For any group $G$ with Klein-four central quotient
$G / Z(G) \cong \mathbb{Z}_2^2$ and any central element $g_0 \in Z(G)$, Chein's loop
`Loop.CheinLoop G hV4 g₀` is a nonassociative RA-loop. -/
theorem thm_L788_const {G : Type*} [Group G] (hV4 : Loop.IsKleinFourCentralQuotient G)
    {g₀ : G} (hg₀ : g₀ ∈ Subgroup.center G) :
    Loop.IsRALoop (Loop.CheinLoop G hV4 g₀) ∧
      ¬ ∀ u v w : Loop.CheinLoop G hV4 g₀, (u * v) * w = u * (v * w) :=
  ⟨Loop.CheinLoop.isRALoop hg₀, Loop.CheinLoop.not_mul_assoc⟩

/-- **Theorem (L788, repaired nonassociative classification)**: Every nonassociative RA-loop $L$ is
isomorphic to `Loop.CheinLoop G hV4 g₀` for a suitable group $G$ with Klein-four central quotient
and $g_0 \in Z(G)$. Note: the nonassociative hypothesis is essential since every `CheinLoop` is
nonassociative (`ErrataWitnesses` proves that associative RA-loops such as `Multiplicative (ZMod 2)`
cannot be realized as `CheinLoop`). -/
theorem thm_L788_nonassoc {L : Type u} [Loop L] (hRA : Loop.IsRALoop L)
    (hna : ¬ ∀ u v w : L, (u * v) * w = u * (v * w)) :
    ∃ (G : Type u) (_ : Group G) (hV4 : Loop.IsKleinFourCentralQuotient G) (g₀ : G),
      g₀ ∈ Subgroup.center G ∧ Nonempty (L ≃* Loop.CheinLoop G hV4 g₀) :=
  hRA.exists_cheinLoop_mulEquiv hna

/-- **Section 3.2.3 (L764) / Theorem (L788) primary splitting**: Every finite nonassociative RA-loop
splits as $L(P, *, p_0) \times A$, where $P$ is a finite $2$-group with Klein-four central quotient,
$p_0 \in Z(P)$, and $A$ is a finite odd-order abelian group. -/
theorem thm_L788_prod_twoGroup {L : Type u} [Loop L] [Finite L] (hRA : Loop.IsRALoop L)
    (hna : ¬ ∀ u v w : L, (u * v) * w = u * (v * w)) :
    ∃ (P : Type u) (_ : Group P) (_ : Finite P) (hVP : Loop.IsKleinFourCentralQuotient P) (p₀ : P)
      (A : Type u) (_ : CommGroup A) (_ : Finite A),
      IsPGroup 2 P ∧ Odd (Nat.card A) ∧ p₀ ∈ Subgroup.center P ∧
        Nonempty (L ≃* Loop.CheinLoop P hVP p₀ × A) :=
  hRA.exists_prod_cheinLoop_twoGroup hna

/-- **Proposition (L792)** (`loop-prop`): Properties of $L = L(G, *, g_0)$ ($g_0 \in Z(G)$):
(a) the central-flip involution $g \mapsto g^*$ is a bijective anti-automorphism of $G$;
(b) $Z(L) = Z(G) \times \{0\}$;
(c) $Z(L)$ coincides with both the left and right nuclei of $L$ (and has index $8$ in $L$). -/
theorem prop_L792 {G : Type*} [Group G] (hV4 : Loop.IsKleinFourCentralQuotient G)
    {g₀ : G} (hg₀ : g₀ ∈ Subgroup.center G) :
    (Function.Bijective (Loop.centralFlip hV4) ∧
      Loop.centralFlip hV4 1 = 1 ∧
      (∀ g h : G, Loop.centralFlip hV4 (g * h) = Loop.centralFlip hV4 h * Loop.centralFlip hV4 g) ∧
      (∀ g : G, Loop.centralFlip hV4 (Loop.centralFlip hV4 g) = g)) ∧
    Loop.center (Loop.CheinLoop G hV4 g₀) =
      {x : Loop.CheinLoop G hV4 g₀ | x.snd = false ∧ x.fst ∈ Subgroup.center G} ∧
    (Loop.leftNucleus (Loop.CheinLoop G hV4 g₀) = Loop.center (Loop.CheinLoop G hV4 g₀) ∧
      Loop.rightNucleus (Loop.CheinLoop G hV4 g₀) = Loop.center (Loop.CheinLoop G hV4 g₀) ∧
      Loop.nucleus (Loop.CheinLoop G hV4 g₀) = Loop.center (Loop.CheinLoop G hV4 g₀)) ∧
    Nat.card (Loop.Quotient (Loop.center (Loop.CheinLoop G hV4 g₀))
      Loop.isNormalSubloop_center) = 8 :=
  ⟨⟨Loop.centralFlip_bijective hV4, Loop.centralFlip_one hV4, Loop.centralFlip_mul hV4,
      Loop.centralFlip_centralFlip hV4⟩,
    Loop.CheinLoop.center_eq hg₀,
    ⟨Loop.CheinLoop.leftNucleus_eq_center hg₀, Loop.CheinLoop.rightNucleus_eq_center hg₀,
      Loop.CheinLoop.nucleus_eq_center hg₀⟩,
    Loop.CheinLoop.card_quotient_center_eq_eight hg₀⟩

end CheinClassification

end Papers.arxiv_2509_04068
