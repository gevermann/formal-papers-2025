module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Niepel, "Parseval-type identities
   for Gowers uniformity norms in finite abelian groups", arXiv:2508.08968,
   https://arxiv.org/abs/2508.08968. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_08968.CubeBasics

import Mathlib.Data.Finset.Powerset

/-!
# Higher-Degree Cubes: Boundary Shift, Corner Completion, and Splittings

Formalization of the second half of Section 2 ("Higher Degree Cubes") of Martin Niepel's
*Parseval-type identities for Gowers uniformity norms in finite abelian groups*
(`arXiv:2508.08968`): boundary degree shifts and face restrictions (Proposition
`\ref{prop:dBshift}`), the short exact sequence and first splitting `\eqref{Pdecomp}`, unique
corner completion, cardinality formulas $|\mathcal{P}^{A,l}(G)| = |G|^{k(|A|,l)}$, corner defects
$\mathcal{D}_{l'}\mathcal{P}^{A,l}(G)$, and the three-way corner-defect splitting
`\eqref{Pdecomp2}` / `\eqref{cornersplit}`.

## Main declarations

* `map_faceSubRestrict_higherDegreeCube`, `map_faceRestrict_higherDegreeCube`,
  `zeroExtendSub`, `map_boundarySub_higherDegreeCube`, `map_boundaryCoord_higherDegreeCube`:
  Proposition 2.3 face-restriction and boundary degree-shift identities.
* `pullbackComplCube`, `faceRestrictCube`, `boundaryCoordCube`, `pullbackComplCube_injective`,
  `boundaryCoordCube_surjective`, `range_pullbackComplCube_eq_ker_boundaryCoordCube`,
  `higherDegreeCubeDecompEquiv`: short exact sequence and first splitting.
* `cornerRestrictHom`, `cornerRestrictEquiv`, `gray_code_step`, `cornerCard`,
  `card_cornerSubtype`, `higherDegreeCubeEquivCornerFunFin`, `natCard_higherDegreeCube`,
  `card_higherDegreeCube`: unique corner completion and cardinality formula.
* `cornerDefect`, `higherDegreeCubeCornerSplitEquiv`, `higherDegreeCubeQuotEquivCornerDefect`,
  `cornerDefectRestrictEquiv`, `cornerDefectPredRestrictEquiv`, `natCard_cornerDefect_pred`,
  `higherDegreeCubeTripleEquiv`: corner-defect splitting, quotient isomorphism, and three-way
  splitting.

## Source correspondence

* `main.tex` (`\label{sec:HDC}`, Section 2):
  * Proposition `\ref{prop:dBshift}`: `map_faceSubRestrict_higherDegreeCube`,
    `map_faceRestrict_higherDegreeCube`, `map_boundarySub_higherDegreeCube`,
    `map_boundaryCoord_higherDegreeCube`.
  * Short exact sequence and splitting `\eqref{Pdecomp}`: `pullbackComplCube_injective`,
    `boundaryCoordCube_surjective`, `range_pullbackComplCube_eq_ker_boundaryCoordCube`,
    `higherDegreeCubeDecompEquiv`.
  * Unique corner completion, eqs. `\eqref{DiffP(A,l)}`, `\eqref{Pdecomp2}`, `\eqref{cornersplit}`,
    `\eqref{Diff2P(A,l)}`, and Remark 2.4: `cornerRestrictEquiv`, `natCard_higherDegreeCube`,
    `cornerDefect`, `higherDegreeCubeCornerSplitEquiv`,
    `higherDegreeCubeQuotEquivCornerDefect`, `cornerDefectRestrictEquiv`,
    `higherDegreeCubeTripleEquiv`.

## Formalization Notes

None.
-/

public section

open Finset
open scoped BigOperators

namespace Papers.arxiv_2508_08968

/-! ### Boundary Degree Shift and Face Restriction (Proposition 2.3) -/

section BoundaryShift

variable {A : Type*} [Fintype A] [DecidableEq A] {G : Type*} [AddCommGroup G]

omit [Fintype A] in
private lemma boundarySub_faceSubRestrict (B : Finset A) (ωB : B → Bool)
    (C' : Finset {a : A // a ∉ B}) (p : (A → Bool) → G)
    (ω'' : {x : {a : A // a ∉ B} // x ∉ C'} → Bool) :
    let C : Finset A := C'.map (Function.Embedding.subtype _)
    let ω_C : {a : A // a ∉ C} → Bool := fun a ↦
      if haB : a.1 ∈ B then ωB ⟨a.1, haB⟩
      else ω'' ⟨⟨a.1, haB⟩, fun hc' ↦ a.2 (Finset.mem_map.mpr ⟨⟨a.1, haB⟩, hc', rfl⟩)⟩
    boundarySub C' (faceSubRestrict B ωB p) ω'' = boundarySub C p ω_C := by
  intro C ω_C
  rw [boundarySub_apply, boundarySub_apply]
  let eC : C' ≃ C :=
    { toFun := fun c' ↦ ⟨c'.1.1, Finset.mem_map.mpr ⟨c'.1, c'.2, rfl⟩⟩
      invFun := fun c ↦
        ⟨⟨c.1, by obtain ⟨⟨a, ha⟩, _, rfl⟩ := Finset.mem_map.mp c.2; exact ha⟩, by
          obtain ⟨⟨a, ha⟩, hc', hca⟩ := Finset.mem_map.mp c.2
          have : a = c.1 := hca
          subst this; exact hc'⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let eFun : (C' → Bool) ≃ (C → Bool) := Equiv.piCongrLeft' (fun _ ↦ Bool) eC
  refine Fintype.sum_equiv eFun _ _ fun ωC' ↦ ?_
  have hw : cubeWeight (eFun ωC') = cubeWeight ωC' :=
    cubeWeight_comp_equiv eC.symm ωC'
  rw [hw, faceSubRestrict_apply]
  refine congrArg ((-1 : ℤ) ^ cubeWeight ωC' • p ·) (funext fun a ↦ ?_)
  by_cases haB : a ∈ B
  · have haC : a ∉ C := fun h ↦ by
      obtain ⟨⟨x, hx⟩, _, rfl⟩ := Finset.mem_map.mp h; exact hx haB
    simp [haB, haC, ω_C]
  · by_cases haC' : (⟨a, haB⟩ : {a : A // a ∉ B}) ∈ C'
    · have haC : a ∈ C := Finset.mem_map.mpr ⟨⟨a, haB⟩, haC', rfl⟩
      simp [haB, haC', haC, eFun, eC]
    · have haC : a ∉ C := fun h ↦ by
        obtain ⟨⟨x, hx⟩, hx', hxa⟩ := Finset.mem_map.mp h
        have : x = a := hxa
        subst this; exact haC' hx'
      simp [haB, haC', haC, ω_C]

/-- Face restriction $C_{s_B^{\omega_B}}$ preserves degree $l$. -/
lemma faceSubRestrict_mem_higherDegreeCube {B : Finset A} {ωB : B → Bool} {l : ℤ}
    {p : (A → Bool) → G} (hp : p ∈ higherDegreeCube A l G) :
    faceSubRestrict B ωB p ∈ higherDegreeCube {a : A // a ∉ B} l G := by
  rw [mem_higherDegreeCube_iff_forall_lt] at hp ⊢
  intro C' hC'
  ext ω''
  rw [boundarySub_faceSubRestrict, hp _ (by rw [Finset.card_map]; exact hC')]
  rfl

/-- Pullback $\bar{\pi}_B^*(q)$ has degree $l$ iff $q$ has degree $l$. -/
lemma pullbackSubCompl_mem_higherDegreeCube_iff (B : Finset A) (l : ℤ)
    (q : ({a : A // a ∉ B} → Bool) → G) :
    pullbackSubCompl B q ∈ higherDegreeCube A l G ↔ q ∈ higherDegreeCube {a : A // a ∉ B} l G := by
  refine ⟨fun h ↦ ?_, fun hq ↦ ?_⟩
  · simpa using faceSubRestrict_mem_higherDegreeCube (B := B) (ωB := fun _ ↦ false) h
  rw [mem_higherDegreeCube_iff_forall_lt] at hq ⊢
  intro D hD
  by_cases hdisj : Disjoint B D
  · let D' : Finset {a : A // a ∉ B} := D.subtype (· ∉ B)
    let eD : D ≃ D' :=
      { toFun := fun d ↦ ⟨⟨d.1, Finset.disjoint_right.mp hdisj d.2⟩,
          Finset.mem_subtype.mpr d.2⟩
        invFun := fun d' ↦ ⟨d'.1.1, Finset.mem_subtype.mp d'.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hcard : D'.card = D.card := by simpa using (Fintype.card_congr eD).symm
    have hqD' := hq D' (by omega)
    ext ω'
    let eFun : (D → Bool) ≃ (D' → Bool) := Equiv.piCongrLeft' (fun _ ↦ Bool) eD
    let ω_q : {x : {a : A // a ∉ B} // x ∉ D'} → Bool := fun x ↦
      ω' ⟨x.1.1, fun hxD ↦ x.2 (Finset.mem_subtype.mpr hxD)⟩
    have hsum : boundarySub D (pullbackSubCompl B q) ω' = boundarySub D' q ω_q := by
      rw [boundarySub_apply, boundarySub_apply]
      refine Fintype.sum_equiv eFun _ _ fun ωD ↦ ?_
      have hw : cubeWeight (eFun ωD) = cubeWeight ωD :=
        cubeWeight_comp_equiv eD.symm ωD
      rw [hw, pullbackSubCompl_apply]
      refine congrArg ((-1 : ℤ) ^ cubeWeight ωD • q ·) (funext fun ⟨a, haB⟩ ↦ ?_)
      by_cases haD : a ∈ D
      · have haD' : (⟨a, haB⟩ : {a : A // a ∉ B}) ∈ D' := Finset.mem_subtype.mpr haD
        simp [haD, haD', eFun, eD]
      · have haD' : (⟨a, haB⟩ : {a : A // a ∉ B}) ∉ D' := by simpa [D'] using haD
        simp [haD, haD', ω_q]
    rw [hsum, hqD', Pi.zero_apply]
    rfl
  · obtain ⟨b, hbB, hbD⟩ := Finset.not_disjoint_iff.mp hdisj
    ext ω'
    rw [boundarySub_apply]
    let e := cubeSplitEquiv (⟨b, hbD⟩ : D)
    have hsum := Fintype.sum_equiv e.symm
      (fun qD ↦ (-1 : ℤ) ^ cubeWeight (e.symm qD) •
        pullbackSubCompl B q (faceSubIncl D (e.symm qD) ω'))
      (fun ωD ↦ (-1 : ℤ) ^ cubeWeight ωD • pullbackSubCompl B q (faceSubIncl D ωD ω'))
      (fun _ ↦ rfl)
    rw [← hsum, Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun ωD' _ ↦ ?_
    rw [Fintype.sum_bool]
    have heq : projSubCompl B (faceSubIncl D (e.symm (ωD', true)) ω') =
        projSubCompl B (faceSubIncl D (e.symm (ωD', false)) ω') := by
      ext ⟨a, haB⟩
      have hab : a ≠ b := fun h ↦ haB (h ▸ hbB)
      by_cases haD : a ∈ D <;> simp [haD, e, hab]
    simp only [e, cubeSplitEquiv_symm_apply, pullbackSubCompl_apply,
      cubeWeight_faceIncl_true, cubeWeight_faceIncl_false]
    have heq' : projSubCompl B (faceSubIncl D (faceIncl ⟨b, hbD⟩ true ωD') ω') =
        projSubCompl B (faceSubIncl D (faceIncl ⟨b, hbD⟩ false ωD') ω') := heq
    rw [heq', pow_succ, mul_zsmul, neg_one_zsmul, zsmul_neg, neg_add_cancel]

/-- Proposition 2.3 (i):
$C_{s_B^{\omega_B}}(\mathcal{P}^{A,l}(G)) = \mathcal{P}^{A \setminus B, l}(G)$. -/
theorem map_faceSubRestrict_higherDegreeCube (B : Finset A) (ωB : B → Bool) (l : ℤ) :
    (higherDegreeCube A l G).map (faceSubRestrict B ωB) =
      higherDegreeCube {a : A // a ∉ B} l G := by
  ext q
  simp only [AddSubgroup.mem_map]
  exact ⟨fun ⟨_, hp, h⟩ ↦ h ▸ faceSubRestrict_mem_higherDegreeCube hp,
    fun hq ↦ ⟨pullbackSubCompl B q, (pullbackSubCompl_mem_higherDegreeCube_iff B l q).mpr hq,
      by simp⟩⟩

/-- Single-coordinate face restriction preserves degree $l$. -/
lemma faceRestrict_mem_higherDegreeCube {i : A} {b : Bool} {l : ℤ} {p : (A → Bool) → G}
    (hp : p ∈ higherDegreeCube A l G) :
    faceRestrict i b p ∈ higherDegreeCube {a : A // a ≠ i} l G := by
  have hsub := faceSubRestrict_mem_higherDegreeCube (B := ({i} : Finset A))
    (ωB := fun _ ↦ b) hp
  let e := singletonComplEquiv i
  have hperm := (permCubeEquiv_mem_higherDegreeCube_iff e l _).mpr hsub
  convert hperm using 1
  ext ω'
  refine congrArg p (funext fun a ↦ ?_)
  by_cases ha : a = i
  · subst ha; simp
  · have ha' : a ∉ ({i} : Finset A) := by simpa using ha
    rw [faceIncl_of_ne i b ω' ha, faceSubIncl_of_notMem ({i} : Finset A) (fun _ ↦ b) _ ha']
    exact congrArg ω' (Subtype.ext rfl)

/-- Single-coordinate complementary pullback preserves and reflects degree $l$. -/
lemma pullbackCompl_mem_higherDegreeCube_iff (i : A) (l : ℤ)
    (q : ({a : A // a ≠ i} → Bool) → G) :
    pullbackCompl i q ∈ higherDegreeCube A l G ↔ q ∈ higherDegreeCube {a : A // a ≠ i} l G := by
  let e := (singletonComplEquiv i).symm
  have h1 := pullbackSubCompl_mem_higherDegreeCube_iff ({i} : Finset A) l (permCubeEquiv e q)
  have heq : pullbackSubCompl ({i} : Finset A) (permCubeEquiv e q) = pullbackCompl i q := by
    ext ω; exact congrArg q (funext fun ⟨a, ha⟩ ↦ rfl)
  rw [heq, permCubeEquiv_mem_higherDegreeCube_iff] at h1
  exact h1

/-- Single-coordinate specialization of Proposition 2.3 (i):
$C_{s_i^b}(\mathcal{P}^{A,l}(G)) = \mathcal{P}^{A \setminus \{i\}, l}(G)$. -/
theorem map_faceRestrict_higherDegreeCube (i : A) (b : Bool) (l : ℤ) :
    (higherDegreeCube A l G).map (faceRestrict i b) = higherDegreeCube {a : A // a ≠ i} l G := by
  ext q
  simp only [AddSubgroup.mem_map]
  exact ⟨fun ⟨_, hp, h⟩ ↦ h ▸ faceRestrict_mem_higherDegreeCube hp,
    fun hq ↦ ⟨pullbackCompl i q, (pullbackCompl_mem_higherDegreeCube_iff i l q).mpr hq, by simp⟩⟩

/-- Boundary operator $\delta_B$ shifts degree down by $|B|$. -/
lemma boundarySub_mem_higherDegreeCube {B : Finset A} {l : ℤ} {p : (A → Bool) → G}
    (hp : p ∈ higherDegreeCube A l G) :
    boundarySub B p ∈ higherDegreeCube {a : A // a ∉ B} (l - B.card) G := by
  rw [mem_higherDegreeCube_iff_forall_lt] at hp ⊢
  intro C' hC'
  let C : Finset A := C'.map (Function.Embedding.subtype _)
  have hdisj : Disjoint B C := Finset.disjoint_left.mpr fun b hb hbC ↦ by
    obtain ⟨⟨_, hx⟩, _, rfl⟩ := Finset.mem_map.mp hbC; exact hx hb
  have hC'eq : C.subtype (· ∉ B) = C' := by
    ext ⟨x, hx⟩
    simp only [Finset.mem_subtype, C, Finset.mem_map, Function.Embedding.coe_subtype,
      Subtype.exists, exists_and_right, exists_eq_right]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hx, h⟩⟩
  have hcard : (B ∪ C).card = B.card + C'.card := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_map]
  have hpBC : boundarySub (B ∪ C) p = 0 := hp (B ∪ C) (by omega)
  ext ω''
  let ω₂ : {x : {a : A // a ∉ B} // x ∉ C.subtype (· ∉ B)} → Bool :=
    fun x ↦ ω'' ⟨x.1, fun hx ↦ x.2 (Finset.mem_subtype.mpr (Finset.mem_map.mpr ⟨x.1, hx, rfl⟩))⟩
  have hcom := boundarySub_union B C p (ω₂ ∘ unionComplEquiv B C)
  have hfun : (ω₂ ∘ unionComplEquiv B C) ∘ (unionComplEquiv B C).symm = ω₂ := by
    ext x; simp
  have hpBC' : boundarySub (B ∪ C) p (ω₂ ∘ unionComplEquiv B C) = 0 := by
    rw [hpBC]; rfl
  rw [hfun] at hcom
  rw [hpBC'] at hcom
  have hCsub : ∀ (ω' : {x : {a : A // a ∉ B} // x ∉ C'} → Bool),
      boundarySub C' (boundarySub B p) ω' =
        boundarySub (C.subtype (· ∉ B)) (boundarySub B p)
          (fun x ↦ ω' ⟨x.1, fun hx ↦ x.2 (Finset.mem_subtype.mpr
            (Finset.mem_map.mpr ⟨x.1, hx, rfl⟩))⟩) := by
    intro ω'
    let eC : C' ≃ ↥(C.subtype (· ∉ B)) :=
      { toFun := fun c ↦ ⟨c.1, Finset.mem_subtype.mpr (Finset.mem_map.mpr ⟨c.1, c.2, rfl⟩)⟩
        invFun := fun c ↦ ⟨c.1, by
          obtain ⟨c', hc', hcx⟩ := Finset.mem_map.mp (Finset.mem_subtype.mp c.2)
          have heqc : c' = c.1 := Subtype.ext hcx
          exact heqc ▸ hc'⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    let eFun : (C' → Bool) ≃ (↥(C.subtype (· ∉ B)) → Bool) :=
      Equiv.piCongrLeft' (fun _ ↦ Bool) eC
    refine Fintype.sum_equiv eFun _ _ fun ωC ↦ ?_
    have hw : cubeWeight (eFun ωC) = cubeWeight ωC :=
      cubeWeight_comp_equiv eC.symm ωC
    rw [hw]
    refine congrArg ((-1 : ℤ) ^ cubeWeight ωC • boundarySub B p ·) (funext fun x ↦ ?_)
    by_cases hx : x ∈ C'
    · have hx' : x ∈ C.subtype (· ∉ B) :=
        Finset.mem_subtype.mpr (Finset.mem_map.mpr ⟨x, hx, rfl⟩)
      simp [hx, hx', eFun, eC]
    · have hx' : x ∉ C.subtype (· ∉ B) := fun h ↦ by
        obtain ⟨c', hc', hcx⟩ := Finset.mem_map.mp (Finset.mem_subtype.mp h)
        have heqc : c' = x := Subtype.ext hcx
        exact hx (heqc ▸ hc')
      simp [hx, hx']
  rw [hCsub ω'']
  exact hcom.symm

omit [Fintype A] [DecidableEq A] in
/-- Zero-extension of $p' \in G^{\{0,1\}^{A \setminus B}}$ to $G^{\{0,1\}^A}$, vanishing outside the
all-`false` $B$-face. -/
@[expose] def zeroExtendSub (B : Finset A) :
    (({a : A // a ∉ B} → Bool) → G) →+ ((A → Bool) → G) where
  toFun p' ω := if ∀ b : B, ω b.1 = false then p' (projSubCompl B ω) else 0
  map_zero' := by ext ω; split_ifs <;> rfl
  map_add' p' q' := by
    ext ω
    simp only [Pi.add_apply]
    split_ifs <;> simp

omit [Fintype A] [DecidableEq A] in
/-- Definitional unfolding of `zeroExtendSub`. -/
lemma zeroExtendSub_def (B : Finset A) (p' : ({a : A // a ∉ B} → Bool) → G) :
    zeroExtendSub B p' = fun ω ↦ if ∀ b : B, ω b.1 = false then p' (projSubCompl B ω) else 0 := rfl

omit [Fintype A] [DecidableEq A] in
/-- Evaluation of `zeroExtendSub`. -/
@[simp, grind =] lemma zeroExtendSub_apply (B : Finset A) (p' : ({a : A // a ∉ B} → Bool) → G)
    (ω : A → Bool) :
    zeroExtendSub B p' ω = if ∀ b : B, ω b.1 = false then p' (projSubCompl B ω) else 0 := rfl

omit [Fintype A] in
/-- Right-inverse property $\delta_B(\mathrm{zeroExtendSub}_B(p')) = p'$. -/
@[simp, grind =] lemma boundarySub_zeroExtendSub (B : Finset A)
    (p' : ({a : A // a ∉ B} → Bool) → G) :
    boundarySub B (zeroExtendSub B p') = p' := by
  ext ω'
  rw [boundarySub_apply]
  have hsingle : ∀ ωB : B → Bool, ωB ≠ (fun _ ↦ false) →
      (-1 : ℤ) ^ cubeWeight ωB • zeroExtendSub B p' (faceSubIncl B ωB ω') = 0 := fun ωB hne ↦ by
    have nh : ¬ ∀ b : B, faceSubIncl B ωB ω' b.1 = false :=
      fun h ↦ hne (funext fun b ↦ by simpa using h b)
    rw [zeroExtendSub_apply, ite_eq_right_iff.mpr (fun h ↦ False.elim (nh h)), zsmul_zero]
  rw [Finset.sum_eq_single (fun _ ↦ false) (fun ωB _ hne ↦ hsingle ωB hne) (by simp)]
  simp

/-- Degree preservation for `zeroExtendSub`: if $p' \in \mathcal{P}^{A \setminus B, l - |B|}(G)$
then $\mathrm{zeroExtendSub}_B(p') \in \mathcal{P}^{A, l}(G)$. -/
lemma zeroExtendSub_mem_higherDegreeCube {B : Finset A} {l : ℤ}
    {p' : ({a : A // a ∉ B} → Bool) → G}
    (hp' : p' ∈ higherDegreeCube {a : A // a ∉ B} (l - B.card) G) :
    zeroExtendSub B p' ∈ higherDegreeCube A l G := by
  rw [mem_higherDegreeCube_iff_forall_lt] at hp' ⊢
  intro D hD
  let D₁ : Finset A := D \ B
  have hdisj : Disjoint D₁ (D ∩ B) := Finset.disjoint_sdiff_inter D B
  have hunion : D₁ ∪ (D ∩ B) = D := Finset.sdiff_union_inter D B
  have hD₁_disj : Disjoint D₁ B := disjoint_sdiff_self_left
  have hD₁_card : (l - B.card : ℤ) < D₁.card := by
    have h1 : D.card = D₁.card + (D ∩ B).card := by
      have hcard := Finset.card_union_of_disjoint hdisj
      rw [hunion] at hcard
      exact hcard
    have h2 : (D ∩ B).card ≤ B.card := Finset.card_le_card Finset.inter_subset_right
    omega
  have hD₁_zero : boundarySub D₁ (zeroExtendSub B p') = 0 := by
    ext ω_rem
    rw [boundarySub_apply]
    by_cases hall :
        ∀ b : B, ω_rem ⟨b.1, fun hbD₁ ↦ Finset.disjoint_right.mp hD₁_disj b.2 hbD₁⟩ = false
    · let D₁' : Finset {a : A // a ∉ B} := D₁.subtype (· ∉ B)
      let eD : D₁ ≃ D₁' :=
        { toFun := fun d ↦ ⟨⟨d.1, Finset.disjoint_left.mp hD₁_disj d.2⟩,
            Finset.mem_subtype.mpr d.2⟩
          invFun := fun d' ↦ ⟨d'.1.1, Finset.mem_subtype.mp d'.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      have hD₁'_card : D₁'.card = D₁.card := by simpa using (Fintype.card_congr eD).symm
      have hp'D₁ : boundarySub D₁' p' = 0 := hp' D₁' (by omega)
      let eFun : (D₁ → Bool) ≃ (D₁' → Bool) := Equiv.piCongrLeft' (fun _ ↦ Bool) eD
      let ω'_p : {x : {a : A // a ∉ B} // x ∉ D₁'} → Bool := fun x ↦
        ω_rem ⟨x.1.1, fun hxD₁ ↦ x.2 (Finset.mem_subtype.mpr hxD₁)⟩
      have hsum : (∑ ωD₁ : D₁ → Bool, (-1 : ℤ) ^ cubeWeight ωD₁ •
          zeroExtendSub B p' (faceSubIncl D₁ ωD₁ ω_rem)) = boundarySub D₁' p' ω'_p := by
        rw [boundarySub_apply]
        refine Fintype.sum_equiv eFun _ _ fun ωD₁ ↦ ?_
        have hw : cubeWeight (eFun ωD₁) = cubeWeight ωD₁ :=
          cubeWeight_comp_equiv eD.symm ωD₁
        have hcond : ∀ b : B, faceSubIncl D₁ ωD₁ ω_rem b.1 = false := fun b ↦ by
          rw [faceSubIncl_of_notMem D₁ ωD₁ ω_rem (Finset.disjoint_right.mp hD₁_disj b.2)]
          exact hall b
        rw [hw, zeroExtendSub_apply, ite_eq_left_iff.mpr (fun nh ↦ False.elim (nh hcond))]
        refine congrArg ((-1 : ℤ) ^ cubeWeight ωD₁ • p' ·) (funext fun ⟨a, haB⟩ ↦ ?_)
        by_cases haD₁ : a ∈ D₁
        · have haD₁' : (⟨a, haB⟩ : {a : A // a ∉ B}) ∈ D₁' := Finset.mem_subtype.mpr haD₁
          simp [haD₁, haD₁', eFun, eD]
        · have haD₁' : (⟨a, haB⟩ : {a : A // a ∉ B}) ∉ D₁' := by simpa [D₁'] using haD₁
          simp [haD₁, haD₁', ω'_p]
      rw [hsum, hp'D₁, Pi.zero_apply]
      rfl
    · refine Finset.sum_eq_zero fun ωD₁ _ ↦ ?_
      have ncond : ¬ ∀ b : B, faceSubIncl D₁ ωD₁ ω_rem b.1 = false := fun h ↦ hall fun b ↦ by
        simpa [Finset.disjoint_right.mp hD₁_disj b.2] using h b
      rw [zeroExtendSub_apply, ite_eq_right_iff.mpr (fun h ↦ False.elim (ncond h)), zsmul_zero]
  rw [← hunion]
  exact boundarySub_eq_zero_of_subset Finset.subset_union_left hD₁_zero

/-- Proposition 2.3 (ii):
$\delta_B(\mathcal{P}^{A,l}(G)) = \mathcal{P}^{A \setminus B, l - |B|}(G)$. -/
theorem map_boundarySub_higherDegreeCube (B : Finset A) (l : ℤ) :
    (higherDegreeCube A l G).map (boundarySub B) =
      higherDegreeCube {a : A // a ∉ B} (l - B.card) G := by
  ext p'
  simp only [AddSubgroup.mem_map]
  exact ⟨fun ⟨_, hp, h⟩ ↦ h ▸ boundarySub_mem_higherDegreeCube hp,
    fun hp' ↦ ⟨zeroExtendSub B p', zeroExtendSub_mem_higherDegreeCube hp',
      boundarySub_zeroExtendSub B p'⟩⟩

/-- Single-coordinate boundary operator $\delta_i$ shifts degree down by $1$. -/
lemma boundaryCoord_mem_higherDegreeCube {i : A} {l : ℤ} {p : (A → Bool) → G}
    (hp : p ∈ higherDegreeCube A l G) :
    boundaryCoord i p ∈ higherDegreeCube {a : A // a ≠ i} (l - 1) G := by
  have hsub := boundarySub_mem_higherDegreeCube (B := ({i} : Finset A)) hp
  rw [Finset.card_singleton, Nat.cast_one] at hsub
  have hperm := (permCubeEquiv_mem_higherDegreeCube_iff (singletonComplEquiv i) (l - 1) _).mpr hsub
  convert hperm using 1
  ext ω'
  rw [permCubeEquiv_apply, boundarySub_singleton]
  rfl

/-- Single-coordinate specialization of Proposition 2.3 (ii):
$\delta_i(\mathcal{P}^{A,l}(G)) = \mathcal{P}^{A \setminus \{i\}, l - 1}(G)$. -/
theorem map_boundaryCoord_higherDegreeCube (i : A) (l : ℤ) :
    (higherDegreeCube A l G).map (boundaryCoord i) =
      higherDegreeCube {a : A // a ≠ i} (l - 1) G := by
  ext q
  simp only [AddSubgroup.mem_map]
  refine ⟨fun ⟨_, hp, h⟩ ↦ h ▸ boundaryCoord_mem_higherDegreeCube hp, fun hq ↦ ?_⟩
  let e := (singletonComplEquiv i).symm
  have hq' : permCubeEquiv e q ∈
      higherDegreeCube {a : A // a ∉ ({i} : Finset A)} (l - ({i} : Finset A).card) G := by
    simpa using (permCubeEquiv_mem_higherDegreeCube_iff e (l - 1) q).mpr hq
  refine ⟨zeroExtendSub {i} (permCubeEquiv e q), zeroExtendSub_mem_higherDegreeCube hq', ?_⟩
  ext ω'
  have hsing := boundarySub_singleton i (zeroExtendSub {i} (permCubeEquiv e q))
    (ω' ∘ singletonComplEquiv i)
  rw [boundarySub_zeroExtendSub] at hsing
  have hqval : permCubeEquiv e q (ω' ∘ singletonComplEquiv i) = q ω' := by
    simp [e, Function.comp_assoc]
  rw [hqval] at hsing
  have hcomp : (ω' ∘ singletonComplEquiv i) ∘ (singletonComplEquiv i).symm = ω' := by
    ext ⟨a, ha⟩; rfl
  rw [hcomp] at hsing
  exact hsing.symm

end BoundaryShift

/-! ### Short Exact Sequence and First Splitting (`Pdecomp`) -/

section FirstSplitting

variable {A : Type*} [Fintype A] [DecidableEq A] {G : Type*} [AddCommGroup G]

/-- Complementary pullback restricted to $\mathcal{P}^{A \setminus \{i\}, l}(G) \to^+
\mathcal{P}^{A, l}(G)$. -/
@[expose] def pullbackComplCube (i : A) (l : ℤ) :
    higherDegreeCube {a : A // a ≠ i} l G →+ higherDegreeCube A l G where
  toFun q := ⟨pullbackCompl i q.1, (pullbackCompl_mem_higherDegreeCube_iff i l q.1).mpr q.2⟩
  map_zero' := Subtype.ext (by simp)
  map_add' _ _ := Subtype.ext (by simp)

/-- Evaluation of `pullbackComplCube`. -/
@[simp, grind =] lemma pullbackComplCube_apply (i : A) (l : ℤ)
    (q : higherDegreeCube {a : A // a ≠ i} l G) :
    (pullbackComplCube i l q : (A → Bool) → G) = pullbackCompl i q.1 := rfl

/-- Face restriction restricted to $\mathcal{P}^{A,l}(G) \to^+
\mathcal{P}^{A \setminus \{i\}, l}(G)$. -/
@[expose] def faceRestrictCube (i : A) (b : Bool) (l : ℤ) :
    higherDegreeCube A l G →+ higherDegreeCube {a : A // a ≠ i} l G where
  toFun p := ⟨faceRestrict i b p.1, faceRestrict_mem_higherDegreeCube p.2⟩
  map_zero' := Subtype.ext (by simp)
  map_add' _ _ := Subtype.ext (by simp)

/-- Evaluation of `faceRestrictCube`. -/
@[simp, grind =] lemma faceRestrictCube_apply (i : A) (b : Bool) (l : ℤ)
    (p : higherDegreeCube A l G) :
    (faceRestrictCube i b l p : ({a : A // a ≠ i} → Bool) → G) = faceRestrict i b p.1 := rfl

/-- Coordinate boundary restricted to $\mathcal{P}^{A,l}(G) \to^+
\mathcal{P}^{A \setminus \{i\}, l - 1}(G)$. -/
@[expose] def boundaryCoordCube (i : A) (l : ℤ) :
    higherDegreeCube A l G →+ higherDegreeCube {a : A // a ≠ i} (l - 1) G where
  toFun p := ⟨boundaryCoord i p.1, boundaryCoord_mem_higherDegreeCube p.2⟩
  map_zero' := Subtype.ext (by simp)
  map_add' _ _ := Subtype.ext (by simp)

/-- Evaluation of `boundaryCoordCube`. -/
@[simp, grind =] lemma boundaryCoordCube_apply (i : A) (l : ℤ) (p : higherDegreeCube A l G) :
    (boundaryCoordCube i l p : ({a : A // a ≠ i} → Bool) → G) = boundaryCoord i p.1 := rfl

/-- Injectivity of $\bar{\pi}_i^* : \mathcal{P}^{A \setminus \{i\}, l}(G) \to^+
\mathcal{P}^{A,l}(G)$. -/
lemma pullbackComplCube_injective (i : A) (l : ℤ) :
    Function.Injective (pullbackComplCube (G := G) i l) := fun _ _ h ↦
  Subtype.ext (pullbackCompl_injective i (congrArg Subtype.val h))

/-- Surjectivity of $\delta_i : \mathcal{P}^{A,l}(G) \to^+
\mathcal{P}^{A \setminus \{i\}, l - 1}(G)$. -/
lemma boundaryCoordCube_surjective (i : A) (l : ℤ) :
    Function.Surjective (boundaryCoordCube (G := G) i l) := fun q ↦ by
  have hmem : q.1 ∈ (higherDegreeCube A l G).map (boundaryCoord i) := by
    rw [map_boundaryCoord_higherDegreeCube]; exact q.2
  obtain ⟨p, hp, hδ⟩ := hmem
  exact ⟨⟨p, hp⟩, Subtype.ext hδ⟩

/-- Exactness at the middle term of
$0 \to \mathcal{P}^{A \setminus \{i\}, l}(G) \to \mathcal{P}^{A,l}(G) \to
\mathcal{P}^{A \setminus \{i\}, l - 1}(G) \to 0$. -/
lemma range_pullbackComplCube_eq_ker_boundaryCoordCube (i : A) (l : ℤ) :
    (pullbackComplCube (G := G) i l).range = (boundaryCoordCube (G := G) i l).ker := by
  ext p
  simp only [AddMonoidHom.mem_range, AddMonoidHom.mem_ker, Subtype.ext_iff,
    pullbackComplCube_apply, boundaryCoordCube_apply]
  refine ⟨fun ⟨q, hq⟩ ↦ hq ▸ boundaryCoord_pullbackCompl i q.1, fun hp ↦ ?_⟩
  obtain ⟨q, hq⟩ := (mem_ker_boundaryCoord_iff i p.1).mp hp
  exact ⟨⟨q, (pullbackCompl_mem_higherDegreeCube_iff i l q).mp (hq.symm ▸ p.2)⟩, hq⟩

private lemma decomp_inv_mem_higherDegreeCube (i : A) (l : ℤ)
    (q₁ : higherDegreeCube {a : A // a ≠ i} l G)
    (q₂ : higherDegreeCube {a : A // a ≠ i} (l - 1) G) :
    (fun ω ↦ if ω i then q₁.1 (projCompl i ω) else q₁.1 (projCompl i ω) + q₂.1 (projCompl i ω)) ∈
      higherDegreeCube A l G := by
  have h1 : pullbackCompl i q₁.1 ∈ higherDegreeCube A l G :=
    (pullbackCompl_mem_higherDegreeCube_iff i l q₁.1).mpr q₁.2
  let e := (singletonComplEquiv i).symm
  have hq₂' : permCubeEquiv e q₂.1 ∈
      higherDegreeCube {a : A // a ∉ ({i} : Finset A)} (l - ({i} : Finset A).card) G := by
    simpa using (permCubeEquiv_mem_higherDegreeCube_iff e (l - 1) q₂.1).mpr q₂.2
  have h2 := zeroExtendSub_mem_higherDegreeCube hq₂'
  have hsum : (fun ω ↦ if ω i then q₁.1 (projCompl i ω) else
      q₁.1 (projCompl i ω) + q₂.1 (projCompl i ω)) =
      pullbackCompl i q₁.1 + zeroExtendSub {i} (permCubeEquiv e q₂.1) := by
    ext ω
    simp only [Pi.add_apply, pullbackCompl_apply, zeroExtendSub_apply, permCubeEquiv_apply]
    cases hω : ω i
    · have hall : ∀ b : ({i} : Finset A), ω b.1 = false := fun ⟨b, hb⟩ ↦ by
        obtain rfl := Finset.mem_singleton.mp hb; exact hω
      simp [hall, e]
      rfl
    · have nhall : ¬ ∀ b : ({i} : Finset A), ω b.1 = false := fun hall ↦ by
        have := hall ⟨i, Finset.mem_singleton_self i⟩; rw [hω] at this; cases this
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (nhall h)), add_zero]
      rfl
  rw [hsum]; exact add_mem h1 h2

/-- First splitting $\mathcal{P}^{A,l}(G) \simeq_+ \mathcal{P}^{A \setminus \{i\}, l}(G) \times
\mathcal{P}^{A \setminus \{i\}, l - 1}(G)$ given by $p \mapsto (p \circ s_i^1, \delta_i p)$. -/
@[expose] def higherDegreeCubeDecompEquiv (i : A) (l : ℤ) :
    higherDegreeCube A l G ≃+
      higherDegreeCube {a : A // a ≠ i} l G × higherDegreeCube {a : A // a ≠ i} (l - 1) G where
  toFun p := (faceRestrictCube i true l p, boundaryCoordCube i l p)
  invFun q :=
    ⟨fun ω ↦ if ω i then q.1.1 (projCompl i ω) else q.1.1 (projCompl i ω) + q.2.1 (projCompl i ω),
      by exact decomp_inv_mem_higherDegreeCube i l q.1 q.2⟩
  left_inv p := by
    ext ω; dsimp only
    cases hω : ω i
    · have hrec : ω = faceIncl i false (projCompl i ω) :=
        hω ▸ (faceIncl_projCoord_projCompl i ω).symm
      conv_rhs => rw [hrec]
      simp [add_sub_cancel]
    · have hrec : ω = faceIncl i true (projCompl i ω) :=
        hω ▸ (faceIncl_projCoord_projCompl i ω).symm
      conv_rhs => rw [hrec]
      simp
  right_inv q := by ext ω' <;> simp
  map_add' p₁ p₂ := by ext ω' <;> simp

/-- Forward evaluation of `higherDegreeCubeDecompEquiv`. -/
@[simp, grind =] lemma higherDegreeCubeDecompEquiv_apply (i : A) (l : ℤ)
    (p : higherDegreeCube A l G) :
    higherDegreeCubeDecompEquiv i l p =
      (faceRestrictCube i true l p, boundaryCoordCube i l p) := rfl

/-- Inverse evaluation of `higherDegreeCubeDecompEquiv`. -/
@[simp, grind =] lemma higherDegreeCubeDecompEquiv_symm_apply (i : A) (l : ℤ)
    (q : higherDegreeCube {a : A // a ≠ i} l G × higherDegreeCube {a : A // a ≠ i} (l - 1) G)
    (ω : A → Bool) :
    ((higherDegreeCubeDecompEquiv i l).symm q : (A → Bool) → G) ω =
      if ω i then q.1.1 (projCompl i ω) else q.1.1 (projCompl i ω) + q.2.1 (projCompl i ω) := rfl

end FirstSplitting

/-! ### Unique Corner Completion, Cardinality, Corner Defect, and Three-Way Splitting -/

section CornerCompletion

/-- Restriction of a degree-$l$ cube to the $l$-dimensional corner $\{|\omega| \le l\}$. -/
@[expose] def cornerRestrictHom (A : Type*) [Fintype A] [DecidableEq A] (l : ℤ)
    (G : Type*) [AddCommGroup G] :
    higherDegreeCube A l G →+ ({ω : A → Bool // (cubeWeight ω : ℤ) ≤ l} → G) where
  toFun p ω := p.1 ω.1
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Evaluation of `cornerRestrictHom`. -/
@[simp, grind =] lemma cornerRestrictHom_apply {A : Type*} [Fintype A] [DecidableEq A]
    {G : Type*} [AddCommGroup G] (l : ℤ) (p : higherDegreeCube A l G)
    (ω : {ω : A → Bool // (cubeWeight ω : ℤ) ≤ l}) :
    cornerRestrictHom A l G p ω = p.1 ω.1 := rfl

private lemma cornerRestrictHom_bijective {G : Type*} [AddCommGroup G] :
    ∀ (n : ℕ) (A : Type*) [Fintype A] [DecidableEq A], Fintype.card A = n →
      ∀ (l : ℤ), Function.Bijective (cornerRestrictHom A l G)
  | 0, A, _, _, hcard, l => by
    have : IsEmpty A := Fintype.card_eq_zero_iff.mp hcard
    by_cases hl : l < 0
    · have hsub : Subsingleton (higherDegreeCube A l G) := by
        rw [higherDegreeCube_of_le_neg_one (by omega)]; infer_instance
      have hempty : IsEmpty {ω : A → Bool // (cubeWeight ω : ℤ) ≤ l} :=
        ⟨fun ⟨ω, hω⟩ ↦ by have := cubeWeight_of_isEmpty ω; omega⟩
      have hsub2 : Subsingleton ({ω : A → Bool // (cubeWeight ω : ℤ) ≤ l} → G) :=
        ⟨fun _ _ ↦ funext fun x ↦ IsEmpty.elim hempty x⟩
      exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun f ↦ ⟨0, Subsingleton.elim _ f⟩⟩
    · have htop : higherDegreeCube A l G = ⊤ :=
        higherDegreeCube_top_of_card_le (by rw [hcard]; omega)
      refine ⟨fun p q h ↦ ?_, fun f ↦ ?_⟩
      · ext ω; exact congrFun h ⟨ω, by rw [cubeWeight_of_isEmpty]; omega⟩
      · refine ⟨⟨fun ω ↦ f ⟨ω, by rw [cubeWeight_of_isEmpty]; omega⟩, by rw [htop]; trivial⟩,
          funext fun ⟨ω, _⟩ ↦ rfl⟩
  | n + 1, A, _, _, hcard, l => by
    obtain ⟨i⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card A)
    let A' := {a : A // a ≠ i}
    have hcard' : Fintype.card A' = n := by
      have h : Fintype.card (Option A') = Fintype.card A :=
        Fintype.card_congr (Equiv.optionSubtypeNe i)
      rw [Fintype.card_option] at h
      omega
    have ih_l := cornerRestrictHom_bijective (G := G) n A' hcard' l
    have ih_pred := cornerRestrictHom_bijective (G := G) n A' hcard' (l - 1)
    constructor
    · intro p₁ p₂ h
      suffices h0 : p₁ - p₂ = 0 from sub_eq_zero.mp h0
      set p := p₁ - p₂
      have hdiff : cornerRestrictHom A l G p = 0 := by rw [map_sub, h, sub_self]
      have hδ0 : boundaryCoordCube i l p = 0 := ih_pred.1 (by
        ext ⟨ω', hω'⟩
        have hF : p.1 (faceIncl i false ω') = 0 :=
          congrFun hdiff ⟨faceIncl i false ω', by rw [cubeWeight_faceIncl_false]; omega⟩
        have hT : p.1 (faceIncl i true ω') = 0 :=
          congrFun hdiff ⟨faceIncl i true ω', by rw [cubeWeight_faceIncl_true]; omega⟩
        simp [hF, hT])
      have h00 : faceRestrictCube i false l p = 0 := ih_l.1 (by
        ext ⟨ω', hω'⟩
        exact congrFun hdiff ⟨faceIncl i false ω', by rw [cubeWeight_faceIncl_false]; exact hω'⟩)
      ext ω
      rw [(faceIncl_projCoord_projCompl i ω).symm]
      cases ω i
      · exact congrFun (congrArg Subtype.val h00) (projCompl i ω)
      · have ht := congrFun (faceRestrict_true_eq_false_sub_boundaryCoord i p.1) (projCompl i ω)
        have hF0 : faceRestrict i false p.1 (projCompl i ω) = 0 :=
          congrFun (congrArg Subtype.val h00) (projCompl i ω)
        have hδ0' : boundaryCoord i p.1 (projCompl i ω) = 0 :=
          congrFun (congrArg Subtype.val hδ0) (projCompl i ω)
        rw [faceRestrict_apply] at ht hF0
        change p.1 (faceIncl i true (projCompl i ω)) = 0
        rw [ht]
        change faceRestrict i false p.1 (projCompl i ω) - boundaryCoord i p.1 (projCompl i ω) = 0
        rw [faceRestrict_apply, hF0, hδ0', sub_zero]
    · intro f
      let f₀ : {ω' : A' → Bool // (cubeWeight ω' : ℤ) ≤ l} → G := fun ⟨ω', hω'⟩ ↦
        f ⟨faceIncl i false ω', by rw [cubeWeight_faceIncl_false]; exact hω'⟩
      let fδ : {ω' : A' → Bool // (cubeWeight ω' : ℤ) ≤ l - 1} → G := fun ⟨ω', hω'⟩ ↦
        f ⟨faceIncl i false ω', by rw [cubeWeight_faceIncl_false]; omega⟩ -
          f ⟨faceIncl i true ω', by rw [cubeWeight_faceIncl_true]; omega⟩
      obtain ⟨q₀, hq₀⟩ := ih_l.2 f₀
      obtain ⟨qδ, hqδ⟩ := ih_pred.2 fδ
      let q₁ : higherDegreeCube A' l G :=
        ⟨q₀.1 - qδ.1, sub_mem q₀.2 (higherDegreeCube_mono (by omega) qδ.2)⟩
      refine ⟨(higherDegreeCubeDecompEquiv i l).symm (q₁, qδ), funext fun ⟨ω, hω⟩ ↦ ?_⟩
      rw [cornerRestrictHom_apply, higherDegreeCubeDecompEquiv_symm_apply]
      have hwt := cubeWeight_faceIncl i (ω i) (projCompl i ω)
      rw [faceIncl_projCoord_projCompl] at hwt
      cases hωi : ω i
      · simp only [hωi, Bool.false_eq_true, ↓reduceIte, add_zero] at hwt
        have hq₀' := congrFun hq₀ ⟨projCompl i ω, by omega⟩
        have hrec : faceIncl i false (projCompl i ω) = ω := hωi ▸ faceIncl_projCoord_projCompl i ω
        simpa [hωi, q₁, sub_add_cancel, f₀, hrec] using hq₀'
      · simp only [hωi, ↓reduceIte] at hwt
        have hq₀' := congrFun hq₀ ⟨projCompl i ω, by omega⟩
        have hqδ' := congrFun hqδ ⟨projCompl i ω, by omega⟩
        have hrec : faceIncl i true (projCompl i ω) = ω := hωi ▸ faceIncl_projCoord_projCompl i ω
        simp only [hωi, ↓reduceIte, cornerRestrictHom_apply, f₀, fδ] at hq₀' hqδ' ⊢
        change q₀.1 (projCompl i ω) - qδ.1 (projCompl i ω) = f ⟨ω, hω⟩
        rw [hq₀', hqδ']
        simp [hrec]

/-- Unique corner completion isomorphism:
$\mathcal{P}^{A,l}(G) \simeq_+ G^{\{\omega \in \{0,1\}^A \mid |\omega| \le l\}}$. -/
@[expose] noncomputable def cornerRestrictEquiv (A : Type*) [Fintype A] [DecidableEq A] (l : ℤ)
    (G : Type*) [AddCommGroup G] :
    higherDegreeCube A l G ≃+ ({ω : A → Bool // (cubeWeight ω : ℤ) ≤ l} → G) :=
  AddEquiv.ofBijective (cornerRestrictHom A l G)
    (by exact cornerRestrictHom_bijective (Fintype.card A) A rfl l)

/-- Evaluation of `cornerRestrictEquiv`. -/
@[simp, grind =] lemma cornerRestrictEquiv_apply {A : Type*} [Fintype A] [DecidableEq A]
    {G : Type*} [AddCommGroup G] (l : ℤ) (p : higherDegreeCube A l G)
    (ω : {ω : A → Bool // (cubeWeight ω : ℤ) ≤ l}) :
    cornerRestrictEquiv A l G p ω = p.1 ω.1 := rfl

/-- Uniqueness of corner completion: $p \in \mathcal{P}^{A,l}(G)$ vanishes iff it vanishes on
$\{|\omega| \le l\}$. -/
lemma cornerRestrictEquiv_eq_zero_iff {A : Type*} [Fintype A] [DecidableEq A]
    {G : Type*} [AddCommGroup G] (l : ℤ) (p : higherDegreeCube A l G) :
    p = 0 ↔ ∀ ω : A → Bool, (cubeWeight ω : ℤ) ≤ l → p.1 ω = 0 := by
  rw [← (cornerRestrictEquiv A l G).map_eq_zero_iff, funext_iff]
  simp [Subtype.forall]

/-- Gray code step identity for vertices $\tilde{\omega}$ with $|\tilde{\omega}| > l$. -/
lemma gray_code_step {A : Type*} [Fintype A] [DecidableEq A] {G : Type*} [AddCommGroup G]
    {l : ℤ} {p : (A → Bool) → G} (hp : p ∈ higherDegreeCube A l G)
    {ω : A → Bool} (hω : l < (cubeWeight ω : ℤ)) :
    let B : Finset A := Finset.univ.filter fun a ↦ ω a = true
    (-1 : ℤ) ^ B.card • p ω =
      -∑ ωB ∈ (Finset.univ : Finset (B → Bool)).erase (fun _ ↦ true),
        (-1 : ℤ) ^ cubeWeight ωB • p (faceSubIncl B ωB (fun _ ↦ false)) := by
  intro B
  rw [mem_higherDegreeCube_iff_forall_lt] at hp
  have hBcard : cubeWeight ω = B.card := rfl
  have h0 := congrFun (hp B (by omega)) (fun _ ↦ false)
  rw [boundarySub_apply, Pi.zero_apply,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (fun _ : B ↦ true))] at h0
  have hωeq : faceSubIncl B (fun _ ↦ true) (fun _ ↦ false) = ω := funext fun a ↦ by
    by_cases ha : a ∈ B
    · simp [(Finset.mem_filter.mp ha).2, ha]
    · have hna : ω a ≠ true := fun h ↦ ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      simp [Bool.eq_false_iff.mpr hna, ha]
  rw [hωeq, cubeWeight_true] at h0
  simp only [Fintype.card_coe] at h0
  exact eq_neg_of_add_eq_zero_left h0

/-- Combinatorial rank $k(d, l) = \sum_{j=0}^{l} \binom{d}{j}$ (with $0$ for $l < 0$). -/
@[expose] def cornerCard (d : ℕ) (l : ℤ) : ℕ :=
  ∑ j ∈ Finset.range (l + 1).toNat, Nat.choose d j

/-- Cardinality of the $l$-corner $\{\omega \in \{0,1\}^A \mid |\omega| \le l\}$. -/
lemma card_cornerSubtype (A : Type*) [Fintype A] [DecidableEq A] (l : ℤ) :
    Fintype.card {ω : A → Bool // (cubeWeight ω : ℤ) ≤ l} = cornerCard (Fintype.card A) l := by
  let e : (A → Bool) ≃ Finset A :=
    { toFun := fun ω ↦ Finset.univ.filter fun a ↦ ω a = true
      invFun := fun S a ↦ decide (a ∈ S)
      left_inv := fun ω ↦ funext fun a ↦ by simp
      right_inv := fun S ↦ by ext a; simp }
  let eSub : {ω : A → Bool // (cubeWeight ω : ℤ) ≤ l} ≃ {S : Finset A // (S.card : ℤ) ≤ l} :=
    { toFun := fun ω ↦ ⟨e ω.1, ω.2⟩
      invFun := fun S ↦ ⟨e.symm S.1, by
        have h : cubeWeight (e.symm S.1) = (e (e.symm S.1)).card := rfl
        rw [e.apply_symm_apply] at h; exact h ▸ S.2⟩
      left_inv := fun ω ↦ Subtype.ext (e.left_inv ω.1)
      right_inv := fun S ↦ Subtype.ext (e.right_inv S.1) }
  rw [Fintype.card_congr eSub]
  by_cases hl : l < 0
  · have h0 : (l + 1).toNat = 0 := by omega
    simp only [cornerCard, h0, Finset.range_zero, Finset.sum_empty]
    have : IsEmpty {S : Finset A // (S.card : ℤ) ≤ l} := ⟨fun ⟨S, hS⟩ ↦ by omega⟩
    exact Fintype.card_eq_zero
  · rw [Fintype.card_subtype]
    have hfilt : (Finset.univ.filter fun S : Finset A ↦ (S.card : ℤ) ≤ l) =
        (Finset.range (l + 1).toNat).biUnion
          (fun j ↦ Finset.powersetCard j (Finset.univ : Finset A)) := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_range, Finset.mem_powersetCard, Finset.subset_univ]
      exact ⟨fun h ↦ ⟨S.card, by omega, rfl⟩, fun ⟨j, hj, hS⟩ ↦ by omega⟩
    rw [hfilt, Finset.card_biUnion]
    · simp [cornerCard, Finset.card_powersetCard]
    · intro j _ k _ hjk
      exact Finset.disjoint_left.mpr fun S h1 h2 ↦
        hjk (by rw [← (Finset.mem_powersetCard.mp h1).2, (Finset.mem_powersetCard.mp h2).2])

/-- Explicit isomorphism $\mathcal{P}^{A,l}(G) \simeq_+ G^{k(|A|,l)}$. -/
noncomputable def higherDegreeCubeEquivCornerFunFin (A : Type*) [Fintype A] [DecidableEq A]
    (l : ℤ) (G : Type*) [AddCommGroup G] :
    higherDegreeCube A l G ≃+ (Fin (cornerCard (Fintype.card A) l) → G) :=
  let e := Fintype.equivFinOfCardEq (card_cornerSubtype A l)
  (cornerRestrictEquiv A l G).trans
    { toFun := fun f i ↦ f (e.symm i)
      invFun := fun g ω ↦ g (e ω)
      left_inv := fun f ↦ funext fun ω ↦ congrArg f (e.symm_apply_apply ω)
      right_inv := fun g ↦ funext fun i ↦ congrArg g (e.apply_symm_apply i)
      map_add' := fun _ _ ↦ rfl }

/-- Cardinality formula `Nat.card (higherDegreeCube A l G) = (Nat.card G) ^ cornerCard |A| l`
for any abelian group `G` (via the isomorphism with `Fin (cornerCard |A| l) → G`). -/
theorem natCard_higherDegreeCube (A : Type*) [Fintype A] [DecidableEq A] (l : ℤ)
    (G : Type*) [AddCommGroup G] :
    Nat.card (higherDegreeCube A l G) = (Nat.card G) ^ cornerCard (Fintype.card A) l := by
  rw [Nat.card_congr (higherDegreeCubeEquivCornerFunFin A l G).toEquiv, Nat.card_fun, Nat.card_fin]

/-- `Fintype.card` version of `natCard_higherDegreeCube`. -/
theorem card_higherDegreeCube (A : Type*) [Fintype A] [DecidableEq A] (l : ℤ)
    (G : Type*) [AddCommGroup G] [Fintype G] [Fintype (higherDegreeCube A l G)] :
    Fintype.card (higherDegreeCube A l G) =
      (Fintype.card G) ^ cornerCard (Fintype.card A) l := by
  simpa [Nat.card_eq_fintype_card] using natCard_higherDegreeCube A l G

/-- The corner-defect subgroup $\mathcal{D}_{l'}\mathcal{P}^{A,l}(G) \le G^{\{0,1\}^A}$ of
degree-$l$ cubes vanishing on the $l'$-corner $\{|\omega| \le l'\}$. -/
@[expose] def cornerDefect (A : Type*) [Fintype A] [DecidableEq A] (l' l : ℤ)
    (G : Type*) [AddCommGroup G] : AddSubgroup ((A → Bool) → G) where
  carrier := {p | p ∈ higherDegreeCube A l G ∧ ∀ ω : A → Bool, (cubeWeight ω : ℤ) ≤ l' → p ω = 0}
  zero_mem' := ⟨zero_mem _, fun _ _ ↦ rfl⟩
  add_mem' := fun hp hq ↦ ⟨add_mem hp.1 hq.1, fun ω hω ↦ by simp [hp.2 ω hω, hq.2 ω hω]⟩
  neg_mem' := fun hp ↦ ⟨neg_mem hp.1, fun ω hω ↦ by simp [hp.2 ω hω]⟩

/-- Membership criterion for `cornerDefect`. -/
@[simp, grind =] lemma mem_cornerDefect_iff {A : Type*} [Fintype A] [DecidableEq A]
    {G : Type*} [AddCommGroup G] (l' l : ℤ) (p : (A → Bool) → G) :
    p ∈ cornerDefect A l' l G ↔
      p ∈ higherDegreeCube A l G ∧ ∀ ω : A → Bool, (cubeWeight ω : ℤ) ≤ l' → p ω = 0 := Iff.rfl

/-- Inclusion $\mathcal{D}_{l'}\mathcal{P}^{A,l}(G) \le \mathcal{P}^{A,l}(G)$. -/
lemma cornerDefect_le_higherDegreeCube {A : Type*} [Fintype A] [DecidableEq A]
    {G : Type*} [AddCommGroup G] (l' l : ℤ) :
    cornerDefect A l' l G ≤ higherDegreeCube A l G := fun _ hp ↦ hp.1

/-- Canonical projection $\mathcal{P}^{A,l}(G) \to^+ \mathcal{P}^{A,l'}(G)$ restricting to the
$l'$-corner and extending. -/
@[expose] noncomputable def cornerProjCube (A : Type*) [Fintype A] [DecidableEq A]
    (l' l : ℤ) (G : Type*) [AddCommGroup G] :
    higherDegreeCube A l G →+ higherDegreeCube A l' G where
  toFun p := (cornerRestrictEquiv A l' G).symm (fun ω ↦ p.1 ω.1)
  map_zero' := (cornerRestrictEquiv A l' G).injective (by
    ext ω
    exact congrFun ((cornerRestrictEquiv A l' G).apply_symm_apply 0) ω)
  map_add' p q := (cornerRestrictEquiv A l' G).injective (by
    ext ω
    have hpq := congrFun ((cornerRestrictEquiv A l' G).apply_symm_apply
      (fun ω ↦ (p + q).1 ω.1)) ω
    have hp := congrFun ((cornerRestrictEquiv A l' G).apply_symm_apply (fun ω ↦ p.1 ω.1)) ω
    have hq := congrFun ((cornerRestrictEquiv A l' G).apply_symm_apply (fun ω ↦ q.1 ω.1)) ω
    change cornerRestrictEquiv A l' G
        ((cornerRestrictEquiv A l' G).symm (fun ω ↦ (p + q).1 ω.1)) ω =
      cornerRestrictEquiv A l' G ((cornerRestrictEquiv A l' G).symm (fun ω ↦ p.1 ω.1) +
        (cornerRestrictEquiv A l' G).symm (fun ω ↦ q.1 ω.1)) ω
    rw [map_add, Pi.add_apply, hpq, hp, hq]; rfl)

section CornerSplit

variable {A : Type*} [Fintype A] [DecidableEq A] {G : Type*} [AddCommGroup G]

private lemma cornerProjCube_eq_on_corner {l' l : ℤ} (p : higherDegreeCube A l G)
    (ω : A → Bool) (hω : (cubeWeight ω : ℤ) ≤ l') :
    (cornerProjCube A l' l G p : (A → Bool) → G) ω = p.1 ω := by
  have h := congrFun ((cornerRestrictEquiv A l' G).apply_symm_apply (fun ω ↦ p.1 ω.1)) ⟨ω, hω⟩
  exact h

private lemma cornerProjCube_of_mem {l' l : ℤ} (p : higherDegreeCube A l G)
    (hp : p.1 ∈ higherDegreeCube A l' G) :
    (cornerProjCube A l' l G p : (A → Bool) → G) = p.1 := by
  have heq : cornerProjCube A l' l G p = ⟨p.1, hp⟩ :=
    (cornerRestrictEquiv A l' G).injective (by
      ext ω
      exact congrFun ((cornerRestrictEquiv A l' G).apply_symm_apply (fun ω ↦ p.1 ω.1)) ω)
  exact congrArg Subtype.val heq

/-- Remark 2.4 splitting for $l' \le l$:
$\mathcal{P}^{A,l}(G) \simeq_+ \mathcal{P}^{A,l'}(G) \times
\mathcal{D}_{l'}\mathcal{P}^{A,l}(G)$. -/
@[expose] noncomputable def higherDegreeCubeCornerSplitEquiv {l' l : ℤ} (hl : l' ≤ l) :
    higherDegreeCube A l G ≃+ higherDegreeCube A l' G × cornerDefect A l' l G where
  toFun p :=
    (cornerProjCube A l' l G p,
      ⟨p.1 - (cornerProjCube A l' l G p).1,
        ⟨sub_mem p.2 (higherDegreeCube_mono hl (cornerProjCube A l' l G p).2),
          (by intro ω hω; rw [Pi.sub_apply, cornerProjCube_eq_on_corner p ω hω, sub_self])⟩⟩)
  invFun q := ⟨q.1.1 + q.2.1, add_mem (higherDegreeCube_mono hl q.1.2) q.2.2.1⟩
  left_inv p := by ext ω; dsimp only; simp [add_sub_cancel]
  right_inv q := by
    rcases q with ⟨p₀, r⟩
    have hp₀ : cornerProjCube A l' l G
        ⟨p₀.1 + r.1, add_mem (higherDegreeCube_mono hl p₀.2) r.2.1⟩ = p₀ :=
      (cornerRestrictEquiv A l' G).injective (by
        ext ⟨ω, hω⟩
        have h := congrFun ((cornerRestrictEquiv A l' G).apply_symm_apply
          (fun ω ↦ p₀.1 ω.1 + r.1 ω.1)) ⟨ω, hω⟩
        change (cornerRestrictEquiv A l' G (cornerProjCube A l' l G
          ⟨p₀.1 + r.1, add_mem (higherDegreeCube_mono hl p₀.2) r.2.1⟩)) ⟨ω, hω⟩ = p₀.1 ω
        simpa [cornerProjCube, r.2.2 ω hω] using h)
    have hp₀v := congrArg Subtype.val hp₀
    ext ω
    · exact congrFun hp₀v ω
    · dsimp only; rw [hp₀v]; simp
  map_add' p₁ p₂ := by
    ext ω
    · simp
    · dsimp only
      change (p₁ + p₂).1 ω - (cornerProjCube A l' l G (p₁ + p₂)).1 ω =
        (p₁.1 ω - (cornerProjCube A l' l G p₁).1 ω) + (p₂.1 ω - (cornerProjCube A l' l G p₂).1 ω)
      rw [map_add, AddSubgroup.coe_add, AddSubgroup.coe_add, Pi.add_apply, Pi.add_apply,
        sub_add_sub_comm]

/-- First coordinate of `higherDegreeCubeCornerSplitEquiv` agrees with `p` on `{|\omega| ≤ l'}`. -/
lemma higherDegreeCubeCornerSplitEquiv_fst_apply_of_le {l' l : ℤ} (hl : l' ≤ l)
    (p : higherDegreeCube A l G) {ω : A → Bool} (hω : (cubeWeight ω : ℤ) ≤ l') :
    ((higherDegreeCubeCornerSplitEquiv hl p).1 : (A → Bool) → G) ω = p.1 ω :=
  cornerProjCube_eq_on_corner p ω hω

/-- Inverse evaluation of `higherDegreeCubeCornerSplitEquiv`. -/
@[simp, grind =] lemma higherDegreeCubeCornerSplitEquiv_symm_apply {l' l : ℤ} (hl : l' ≤ l)
    (q : higherDegreeCube A l' G × cornerDefect A l' l G) (ω : A → Bool) :
    ((higherDegreeCubeCornerSplitEquiv hl).symm q : (A → Bool) → G) ω = q.1.1 ω + q.2.1 ω := rfl

/-- Quotient isomorphism $\mathcal{P}^{A,l}(G) / \mathcal{P}^{A,l'}(G) \simeq_+
\mathcal{D}_{l'}\mathcal{P}^{A,l}(G)$ for $l' \le l$ (eq. `\eqref{DiffP(A,l)}`). -/
noncomputable def higherDegreeCubeQuotEquivCornerDefect {l' l : ℤ} (hl : l' ≤ l) :
    (higherDegreeCube A l G ⧸
        (higherDegreeCube A l' G).comap (higherDegreeCube A l G).subtype) ≃+
      cornerDefect A l' l G := by
  let H := (higherDegreeCube A l' G).comap (higherDegreeCube A l G).subtype
  let φ : higherDegreeCube A l G →+ cornerDefect A l' l G :=
    (AddMonoidHom.snd _ _).comp (higherDegreeCubeCornerSplitEquiv hl).toAddMonoidHom
  have hker : ∀ p : higherDegreeCube A l G, φ p = 0 ↔ p ∈ H := fun p ↦ by
    simp only [φ, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, AddMonoidHom.coe_snd,
      H, AddSubgroup.mem_comap, AddSubgroup.coe_subtype]
    refine ⟨fun hr ↦ ?_, fun hp ↦ ?_⟩
    · have h0 : p.1 - (cornerProjCube A l' l G p).1 = 0 := congrArg Subtype.val hr
      rw [sub_eq_zero.mp h0]; exact (cornerProjCube A l' l G p).2
    · ext ω; change p.1 ω - (cornerProjCube A l' l G p).1 ω = 0
      rw [cornerProjCube_of_mem p hp, sub_self]
  refine
    { toFun := QuotientAddGroup.lift H φ (fun p hp ↦ (hker p).mpr hp)
      invFun := fun r ↦ QuotientAddGroup.mk ((higherDegreeCubeCornerSplitEquiv hl).symm (0, r))
      left_inv := fun q ↦ Quotient.inductionOn q fun p ↦ by
        apply QuotientAddGroup.eq.mpr
        rw [← hker]
        have h0 : φ (-((higherDegreeCubeCornerSplitEquiv hl).symm (0, φ p)) + p) = 0 := by
          rw [map_add, map_neg]
          have hright : φ ((higherDegreeCubeCornerSplitEquiv hl).symm (0, φ p)) = φ p := by
            change ((higherDegreeCubeCornerSplitEquiv hl)
              ((higherDegreeCubeCornerSplitEquiv hl).symm (0, φ p))).2 = φ p
            rw [(higherDegreeCubeCornerSplitEquiv hl).apply_symm_apply]
          rw [hright, neg_add_cancel]
        exact h0
      right_inv := fun r ↦
        congrArg Prod.snd ((higherDegreeCubeCornerSplitEquiv hl).apply_symm_apply (0, r))
      map_add' := fun _ _ ↦ map_add _ _ _ }

/-- Restriction of $\mathcal{D}_{l'}\mathcal{P}^{A,l}(G)$ to the annulus
$\{\omega \in \{0,1\}^A \mid l' < |\omega| \le l\}$ (Remark 2.4). -/
noncomputable def cornerDefectRestrictEquiv {l' l : ℤ} (hl : l' ≤ l) :
    cornerDefect A l' l G ≃+
      ({ω : A → Bool // l' < (cubeWeight ω : ℤ) ∧ (cubeWeight ω : ℤ) ≤ l} → G) := by
  let φ : cornerDefect A l' l G →+
      ({ω : A → Bool // l' < (cubeWeight ω : ℤ) ∧ (cubeWeight ω : ℤ) ≤ l} → G) :=
    { toFun := fun r ω ↦ r.1 ω.1, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  refine AddEquiv.ofBijective φ ⟨fun r₁ r₂ h ↦ ?_, fun f ↦ ?_⟩
  · suffices h0 : r₁ - r₂ = 0 from sub_eq_zero.mp h0
    set r := r₁ - r₂
    have h0' : (⟨r.1, r.2.1⟩ : higherDegreeCube A l G) = 0 := by
      rw [cornerRestrictEquiv_eq_zero_iff]
      intro ω hω
      by_cases hω' : (cubeWeight ω : ℤ) ≤ l'
      · exact r.2.2 ω hω'
      · exact sub_eq_zero.mpr (congrFun h ⟨ω, ⟨by omega, hω⟩⟩)
    ext ω; exact congrFun (congrArg Subtype.val h0') ω
  · let g : {ω : A → Bool // (cubeWeight ω : ℤ) ≤ l} → G := fun ⟨ω, hω⟩ ↦
      if h : l' < (cubeWeight ω : ℤ) then f ⟨ω, ⟨h, hω⟩⟩ else 0
    obtain ⟨p, hp⟩ := (cornerRestrictEquiv A l G).surjective g
    have hp_vanish : ∀ ω : A → Bool, (cubeWeight ω : ℤ) ≤ l' → p.1 ω = 0 := fun ω hω ↦ by
      have hp' := congrFun hp ⟨ω, by omega⟩
      simp only [cornerRestrictEquiv_apply, g] at hp'
      have nlt : ¬ l' < (cubeWeight ω : ℤ) := by omega
      rw [hp', dite_eq_right_iff.mpr (fun hlt ↦ False.elim (nlt hlt))]
    refine ⟨⟨p.1, ⟨p.2, hp_vanish⟩⟩, funext fun ⟨ω, hω⟩ ↦ ?_⟩
    have hp' := congrFun hp ⟨ω, hω.2⟩
    simpa [φ, g, hω.1] using hp'

/-- Specialization of `cornerDefectRestrictEquiv` for $l' = l - 1$:
$\mathcal{D}_{l-1}\mathcal{P}^{A,l}(G) \simeq_+ G^{\{\omega \in \{0,1\}^A \mid |\omega| = l\}}$. -/
noncomputable def cornerDefectPredRestrictEquiv (l : ℤ) :
    cornerDefect A (l - 1) l G ≃+ ({ω : A → Bool // (cubeWeight ω : ℤ) = l} → G) :=
  let e : {ω : A → Bool // l - 1 < (cubeWeight ω : ℤ) ∧ (cubeWeight ω : ℤ) ≤ l} ≃
      {ω : A → Bool // (cubeWeight ω : ℤ) = l} :=
    { toFun := fun ⟨ω, hω⟩ ↦ ⟨ω, by omega⟩
      invFun := fun ⟨ω, hω⟩ ↦ ⟨ω, ⟨by omega, by omega⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  (cornerDefectRestrictEquiv (by omega : l - 1 ≤ l)).trans
    { toFun := fun f ω ↦ f (e.symm ω)
      invFun := fun g ω ↦ g (e ω)
      left_inv := fun f ↦ funext fun ω ↦ congrArg f (e.symm_apply_apply ω)
      right_inv := fun g ↦ funext fun ω ↦ congrArg g (e.apply_symm_apply ω)
      map_add' := fun _ _ ↦ rfl }

end CornerSplit

/-- Cardinality $|\mathcal{D}_{l-1}\mathcal{P}^{A,l}(G)| = |G|^{\binom{|A|}{l}}$ for $l \ge 0$
and any abelian group $G$. -/
theorem natCard_cornerDefect_pred {A : Type*} [Fintype A] [DecidableEq A] (l : ℤ) (hl : 0 ≤ l)
    (G : Type*) [AddCommGroup G] :
    Nat.card (cornerDefect A (l - 1) l G) =
      (Nat.card G) ^ Nat.choose (Fintype.card A) l.toNat := by
  rw [Nat.card_congr (cornerDefectPredRestrictEquiv (A := A) l (G := G)).toEquiv, Nat.card_fun]
  congr 1
  let e : (A → Bool) ≃ Finset A :=
    { toFun := fun ω ↦ Finset.univ.filter fun a ↦ ω a = true
      invFun := fun S a ↦ decide (a ∈ S)
      left_inv := fun ω ↦ funext fun a ↦ by simp
      right_inv := fun S ↦ by ext a; simp }
  let eSub : {ω : A → Bool // (cubeWeight ω : ℤ) = l} ≃ {S : Finset A // S.card = l.toNat} :=
    { toFun := fun ω ↦ ⟨e ω.1, by have h := ω.2; change ((e ω.1).card : ℤ) = l at h; omega⟩
      invFun := fun S ↦ ⟨e.symm S.1, by
        have : cubeWeight (e.symm S.1) = (e (e.symm S.1)).card := rfl
        rw [e.apply_symm_apply] at this; omega⟩
      left_inv := fun ω ↦ Subtype.ext (e.left_inv ω.1)
      right_inv := fun S ↦ Subtype.ext (e.right_inv S.1) }
  rw [Nat.card_eq_fintype_card, Fintype.card_congr eSub, Fintype.card_subtype]
  have hfilt : (Finset.univ.filter fun S : Finset A ↦ S.card = l.toNat) =
      Finset.powersetCard l.toNat (Finset.univ : Finset A) := by ext S; simp
  rw [hfilt, Finset.card_powersetCard, Finset.card_univ]

section CornerTriple

variable {A : Type*} [Fintype A] [DecidableEq A] {G : Type*} [AddCommGroup G]

/-- The pullback $(r_d, r_d) = \bar{\pi}_i^*(r_d)$ of a corner defect lies in
$\mathcal{D}_{l-1}\mathcal{P}^{A,l}(G)$. -/
lemma pullbackCompl_mem_cornerDefect (i : A) (l : ℤ)
    {r : ({a : A // a ≠ i} → Bool) → G} (hr : r ∈ cornerDefect {a : A // a ≠ i} (l - 1) l G) :
    pullbackCompl i r ∈ cornerDefect A (l - 1) l G :=
  ⟨(pullbackCompl_mem_higherDegreeCube_iff i l r).mpr hr.1,
    fun ω hω ↦ hr.2 (projCompl i ω) (by have := cubeWeight_projCompl_le i ω; omega)⟩

/-- Three-way corner-defect splitting (eqs. `\eqref{Pdecomp2}` and `\eqref{cornersplit}`):
$\mathcal{P}^{A,l}(G) \simeq_+ \mathcal{P}^{A \setminus \{i\}, l-1}(G) \times
\mathcal{P}^{A \setminus \{i\}, l-1}(G) \times
\mathcal{D}_{l-1}\mathcal{P}^{A \setminus \{i\}, l}(G)$
via $p = (r_{0_i} + r_{d_i}, r_{1_i} + r_{d_i})$. -/
@[expose] noncomputable def higherDegreeCubeTripleEquiv (i : A) (l : ℤ) :
    higherDegreeCube A l G ≃+
      higherDegreeCube {a : A // a ≠ i} (l - 1) G ×
        higherDegreeCube {a : A // a ≠ i} (l - 1) G ×
        cornerDefect {a : A // a ≠ i} (l - 1) l G where
  toFun p :=
    let split₀ := higherDegreeCubeCornerSplitEquiv (by omega : l - 1 ≤ l)
      (faceRestrictCube i false l p)
    (split₀.1, split₀.1 - boundaryCoordCube i l p, split₀.2)
  invFun t :=
    let q₁ : higherDegreeCube {a : A // a ≠ i} l G :=
      ⟨t.2.1.1 + t.2.2.1, add_mem (higherDegreeCube_mono (by omega) t.2.1.2) t.2.2.2.1⟩
    (higherDegreeCubeDecompEquiv i l).symm (q₁, t.1 - t.2.1)
  left_inv p := by
    dsimp only
    set split₀ := higherDegreeCubeCornerSplitEquiv (by omega : l - 1 ≤ l)
      (faceRestrictCube i false l p)
    have hsum₀ : split₀.1.1 + split₀.2.1 = faceRestrict i false p.1 :=
      congrArg Subtype.val ((higherDegreeCubeCornerSplitEquiv (by omega : l - 1 ≤ l)).left_inv
        (faceRestrictCube i false l p))
    ext ω
    rw [higherDegreeCubeDecompEquiv_symm_apply]
    cases hω : ω i
    · have hrec : ω = faceIncl i false (projCompl i ω) :=
        hω ▸ (faceIncl_projCoord_projCompl i ω).symm
      conv_rhs => rw [hrec]
      have h0 := congrFun hsum₀ (projCompl i ω)
      simp only [Pi.add_apply, AddSubgroup.coe_sub, boundaryCoordCube_apply,
        faceRestrict_apply] at h0 ⊢
      have hδ : (split₀.1.1 (projCompl i ω) - boundaryCoord i p.1 (projCompl i ω)) +
          split₀.2.1 (projCompl i ω) +
          (split₀.1.1 (projCompl i ω) -
            (split₀.1.1 (projCompl i ω) - boundaryCoord i p.1 (projCompl i ω))) =
          split₀.1.1 (projCompl i ω) + split₀.2.1 (projCompl i ω) := by
        rw [sub_sub_cancel, add_comm (split₀.1.1 _ - _), add_assoc, sub_add_cancel, add_comm]
      change (split₀.1.1 (projCompl i ω) - boundaryCoord i p.1 (projCompl i ω)) +
          split₀.2.1 (projCompl i ω) +
          (split₀.1.1 (projCompl i ω) -
            (split₀.1.1 (projCompl i ω) - boundaryCoord i p.1 (projCompl i ω))) =
          p.1 (faceIncl i false (projCompl i ω))
      rw [hδ, h0]
    · have hrec : ω = faceIncl i true (projCompl i ω) :=
        hω ▸ (faceIncl_projCoord_projCompl i ω).symm
      conv_rhs => rw [hrec]
      have h0 := congrFun hsum₀ (projCompl i ω)
      simp only [Pi.add_apply, AddSubgroup.coe_sub, boundaryCoordCube_apply,
        faceRestrict_apply] at h0 ⊢
      change (split₀.1.1 (projCompl i ω) - boundaryCoord i p.1 (projCompl i ω)) +
          split₀.2.1 (projCompl i ω) = p.1 (faceIncl i true (projCompl i ω))
      have hsub1 : (split₀.1.1 (projCompl i ω) -
            (p.1 (faceIncl i false (projCompl i ω)) - p.1 (faceIncl i true (projCompl i ω)))) +
          split₀.2.1 (projCompl i ω) =
          (split₀.1.1 (projCompl i ω) + split₀.2.1 (projCompl i ω)) -
            p.1 (faceIncl i false (projCompl i ω)) + p.1 (faceIncl i true (projCompl i ω)) := by
        simp only [sub_eq_add_neg, neg_add, neg_neg, add_assoc]
        congr 1
        rw [add_comm (p.1 (faceIncl i true (projCompl i ω))) (split₀.2.1 _),
          ← add_assoc, add_comm (-p.1 (faceIncl i false (projCompl i ω))) (split₀.2.1 _),
          add_assoc]
      rw [boundaryCoord_apply, hsub1, h0, sub_self, zero_add]
  right_inv t := by
    rcases t with ⟨r₀, r₁, r_d⟩
    dsimp only
    set q₁ : higherDegreeCube {a : A // a ≠ i} l G :=
      ⟨r₁.1 + r_d.1, add_mem (higherDegreeCube_mono (by omega) r₁.2) r_d.2.1⟩
    set p := (higherDegreeCubeDecompEquiv i l).symm (q₁, r₀ - r₁)
    have hpF : faceRestrictCube i false l p =
        (higherDegreeCubeCornerSplitEquiv (by omega : l - 1 ≤ l)).symm (r₀, r_d) := by
      ext ω'
      simp only [faceRestrictCube_apply, faceRestrict_apply,
        higherDegreeCubeCornerSplitEquiv_symm_apply]
      rw [show (p : (A → Bool) → G) (faceIncl i false ω') =
          (r₁.1 ω' + r_d.1 ω') + (r₀.1 ω' - r₁.1 ω') by simp [p, q₁],
        add_assoc, add_comm (r_d.1 ω'), ← add_assoc, add_sub_cancel, add_comm]
    have hsplit : higherDegreeCubeCornerSplitEquiv (by omega : l - 1 ≤ l)
        (faceRestrictCube i false l p) = (r₀, r_d) := by
      rw [hpF]; exact (higherDegreeCubeCornerSplitEquiv (by omega : l - 1 ≤ l)).right_inv (r₀, r_d)
    have hδ : boundaryCoordCube i l p = r₀ - r₁ := by
      ext ω'
      simp only [boundaryCoordCube_apply, boundaryCoord_apply, AddSubgroup.coe_sub, Pi.sub_apply]
      rw [show (p : (A → Bool) → G) (faceIncl i false ω') =
          (r₁.1 ω' + r_d.1 ω') + (r₀.1 ω' - r₁.1 ω') by simp [p, q₁],
        show (p : (A → Bool) → G) (faceIncl i true ω') = r₁.1 ω' + r_d.1 ω' by simp [p, q₁],
        add_sub_cancel_left]
    rw [hsplit]
    exact Prod.ext rfl (Prod.ext (by simp [hδ]) rfl)
  map_add' p₁ p₂ := by
    dsimp only
    ext ω' <;> simp [map_add, sub_add_sub_comm]

/-- Explicit inverse evaluation of `higherDegreeCubeTripleEquiv` (`\eqref{cornersplit}`). -/
@[simp, grind =] lemma higherDegreeCubeTripleEquiv_symm_apply (i : A) (l : ℤ)
    (t : higherDegreeCube {a : A // a ≠ i} (l - 1) G ×
      higherDegreeCube {a : A // a ≠ i} (l - 1) G ×
      cornerDefect {a : A // a ≠ i} (l - 1) l G)
    (ω : A → Bool) :
    ((higherDegreeCubeTripleEquiv i l).symm t : (A → Bool) → G) ω =
      if ω i then t.2.1.1 (projCompl i ω) + t.2.2.1 (projCompl i ω)
      else t.1.1 (projCompl i ω) + t.2.2.1 (projCompl i ω) := by
  change ((higherDegreeCubeDecompEquiv i l).symm
    (⟨t.2.1.1 + t.2.2.1, add_mem (higherDegreeCube_mono (by omega) t.2.1.2) t.2.2.2.1⟩,
      t.1 - t.2.1) : (A → Bool) → G) ω = _
  rw [higherDegreeCubeDecompEquiv_symm_apply]
  cases hω : ω i
  · simp only [Bool.false_eq_true, ↓reduceIte, Pi.add_apply, AddSubgroup.coe_sub, Pi.sub_apply]
    rw [add_assoc, add_comm (t.2.2.1 _), ← add_assoc, add_sub_cancel, add_comm]
  · simp

/-- On the $0_i$ face, $p \circ s_i^0 = r_{0_i} + r_{d_i}$. -/
lemma faceRestrict_false_eq_add_of_triple (i : A) (l : ℤ) (p : higherDegreeCube A l G)
    (ω' : {a : A // a ≠ i} → Bool) :
    p.1 (faceIncl i false ω') =
      (higherDegreeCubeTripleEquiv i l p).1.1 ω' +
        (higherDegreeCubeTripleEquiv i l p).2.2.1 ω' := by
  have h := congrFun (congrArg Subtype.val
    ((higherDegreeCubeTripleEquiv i l).left_inv p)) (faceIncl i false ω')
  change ((higherDegreeCubeTripleEquiv i l).symm
      (higherDegreeCubeTripleEquiv i l p) : (A → Bool) → G) (faceIncl i false ω') =
    p.1 (faceIncl i false ω') at h
  rw [higherDegreeCubeTripleEquiv_symm_apply] at h
  simpa using h.symm

/-- On the $1_i$ face, $p \circ s_i^1 = r_{1_i} + r_{d_i}$. -/
lemma faceRestrict_true_eq_add_of_triple (i : A) (l : ℤ) (p : higherDegreeCube A l G)
    (ω' : {a : A // a ≠ i} → Bool) :
    p.1 (faceIncl i true ω') =
      (higherDegreeCubeTripleEquiv i l p).2.1.1 ω' +
        (higherDegreeCubeTripleEquiv i l p).2.2.1 ω' := by
  have h := congrFun (congrArg Subtype.val
    ((higherDegreeCubeTripleEquiv i l).left_inv p)) (faceIncl i true ω')
  change ((higherDegreeCubeTripleEquiv i l).symm
      (higherDegreeCubeTripleEquiv i l p) : (A → Bool) → G) (faceIncl i true ω') =
    p.1 (faceIncl i true ω') at h
  rw [higherDegreeCubeTripleEquiv_symm_apply] at h
  simpa using h.symm

/-- On the $(l-1)$-corner of the $0_i$ face, $p(\omega', 0_i) = r_{0_i}(\omega')$. -/
lemma faceRestrict_false_eq_of_triple_of_le (i : A) (l : ℤ) (p : higherDegreeCube A l G)
    {ω' : {a : A // a ≠ i} → Bool} (hω' : (cubeWeight ω' : ℤ) ≤ l - 1) :
    p.1 (faceIncl i false ω') = (higherDegreeCubeTripleEquiv i l p).1.1 ω' := by
  rw [faceRestrict_false_eq_add_of_triple,
    (higherDegreeCubeTripleEquiv i l p).2.2.2.2 ω' hω', add_zero]

/-- On the $(l-1)$-corner of the $1_i$ face, $p(\omega', 1_i) = r_{1_i}(\omega')$. -/
lemma faceRestrict_true_eq_of_triple_of_le (i : A) (l : ℤ) (p : higherDegreeCube A l G)
    {ω' : {a : A // a ≠ i} → Bool} (hω' : (cubeWeight ω' : ℤ) ≤ l - 1) :
    p.1 (faceIncl i true ω') = (higherDegreeCubeTripleEquiv i l p).2.1.1 ω' := by
  rw [faceRestrict_true_eq_add_of_triple,
    (higherDegreeCubeTripleEquiv i l p).2.2.2.2 ω' hω', add_zero]

/-- The corner defect $r_{d_i}$ satisfies $r_{d_i} = p_{0_i} - r_{0_i} = p_{1_i} - r_{1_i}$. -/
lemma triple_cornerDefect_eq_sub (i : A) (l : ℤ) (p : higherDegreeCube A l G)
    (ω' : {a : A // a ≠ i} → Bool) :
    (higherDegreeCubeTripleEquiv i l p).2.2.1 ω' =
        p.1 (faceIncl i false ω') - (higherDegreeCubeTripleEquiv i l p).1.1 ω' ∧
      (higherDegreeCubeTripleEquiv i l p).2.2.1 ω' =
        p.1 (faceIncl i true ω') - (higherDegreeCubeTripleEquiv i l p).2.1.1 ω' :=
  ⟨by rw [faceRestrict_false_eq_add_of_triple, add_sub_cancel_left],
    by rw [faceRestrict_true_eq_add_of_triple, add_sub_cancel_left]⟩

end CornerTriple

end CornerCompletion

end Papers.arxiv_2508_08968
