module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chinmay Giridhar, Philipp Vojta, Zohar
   Nussinov, Gerardo Ortiz, Andriy H. Nevidomskyy, "Algebraic Fusion in a (2+1)-dimensional
   Lattice Model with Generalized Symmetries", arXiv:2512.21436 (v1),
   https://arxiv.org/abs/2512.21436. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_21436.TorusDuality
public import Papers.arxiv_2512_21436.SubsystemSymmetry
public import Papers.arxiv_2512_21436.TorusCircuitSteps

/-!
# Torus Ancilla, Projector, and $\mathcal{D} \times \mathcal{D}$ Fusion Dualities

Formalizes the boundary ancilla conjugation images under `uTorus` and `uTorusEM`, the subsystem
symmetry and squared-duality ancilla maps under `uTorusEM * uTorusEM` (including the repaired
boundary column identity), the dual projector relations between `projPlus` and `projEta`, and the
finite-torus $\mathcal{D} \times \mathcal{D}$ fusion decomposition into $2^{L_x + L_y - 1}$
ancilla twist sectors under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2512_21436

open QuantumInformation

section AncillaAndSquaredDualities

/-- Shifted corner symmetry operator $X_{(1,1)} \prod_{m \ne 1, n \ne 1} X_{(m,n)}$ (SM I.A). -/
noncomputable def cornerSymmOpShift (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] :
    extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly :=
  extX (1, 1) * (Finset.univ.filter (fun q : TorusSite Lx Ly ↦ q.1 ≠ 1 ∧ q.2 ≠ 1)).noncommProd
    extX (fun _ _ _ _ _ ↦ extX_comm _ _)
lemma cornerSymmOpShift_def (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] :
    cornerSymmOpShift Lx Ly = extX (1, 1) *
      (Finset.univ.filter (fun q : TorusSite Lx Ly ↦ q.1 ≠ 1 ∧ q.2 ≠ 1)).noncommProd
        extX (fun _ _ _ _ _ ↦ extX_comm _ _) := by rfl

variable {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]

private lemma extBarePlaquette_comm_ancZ (q : TorusSite Lx Ly) (s : BoundarySite Lx Ly) :
    Commute (extBarePlaquette q) (ancZ s) := by
  rw [Commute, SemiconjBy, extBarePlaquette_def, ancZ_def, ← pauliZProd_singleton, pauliZProd_comm]

private lemma conj_noncommProd {α A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    (u : unitary A) (S : Finset α) (f : α → A)
    (hf : (↑S : Set α).Pairwise (Function.onFun Commute f)) :
    Unitary.conjStarAlgAut ℂ A u (S.noncommProd f hf) =
      S.noncommProd (fun a ↦ Unitary.conjStarAlgAut ℂ A u (f a))
        (fun _ ha _ hb hne ↦ (hf ha hb hne).map (Unitary.conjStarAlgAut ℂ A u)) :=
  Finset.map_noncommProd S f hf (Unitary.conjStarAlgAut ℂ A u)

private lemma noncommProd_univ_shift {M G : Type*} [AddGroup G] [Fintype G] [Monoid M]
    (a : G) (f : G → M) (hf : ∀ x y, Commute (f x) (f y)) :
    Finset.univ.noncommProd (fun x ↦ f (x + a)) (fun _ _ _ _ _ ↦ hf _ _) =
      Finset.univ.noncommProd f (fun _ _ _ _ _ ↦ hf _ _) := by
  classical
  exact (noncommProd_image Finset.univ (Equiv.addRight a) (Equiv.addRight a).injective f
    (fun _ _ _ _ _ ↦ hf _ _)).symm.trans (Finset.noncommProd_congr
    (Finset.eq_univ_iff_forall.mpr fun x ↦ Finset.mem_image.mpr
      ⟨x - a, Finset.mem_univ _, sub_add_cancel x a⟩) (fun _ _ ↦ rfl) _)

private lemma commute_noncommProd {α β M : Type*} [Monoid M] (S : Finset α) (T : Finset β)
    (f : α → M) (g : β → M) (hS : (↑S : Set α).Pairwise (Function.onFun Commute f))
    (hT : (↑T : Set β).Pairwise (Function.onFun Commute g))
    (hfg : ∀ a ∈ S, ∀ b ∈ T, Commute (f a) (g b)) :
    Commute (S.noncommProd f hS) (T.noncommProd g hT) :=
  (Finset.noncommProd_commute S f hS _ fun a ha ↦
    (Finset.noncommProd_commute T g hT (f a) fun b hb ↦ hfg a ha b hb).symm).symm

/-- Image of row ancilla `ancZ ⟨(0, j), Or.inl rfl⟩` (`j ≠ 0`) under `uTorus` (SM I.A). -/
theorem conjStarAlgAut_uTorus_ancZ_0y (hLy : 3 ≤ Ly) (hLxLy : Ly ≤ Lx) (j : ZMod Ly)
    (hj : j ≠ 0) : Unitary.conjStarAlgAut ℂ (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly) uTorus
      (ancZ ⟨(0, j), Or.inl rfl⟩) = extEtaRow j :=
  (map_ancZ_of_extAut (by omega) (by omega) (Unitary.conjStarAlgAut ℂ _ uTorus).toAlgEquiv.toAlgHom
    (conjStarAlgAut_uTorus_extPlaquette hLy hLxLy)).1 j hj

/-- Image of column ancilla `ancZ ⟨(i, 0), Or.inr rfl⟩` (`i ≠ 0`) under `uTorus` (SM I.A). -/
theorem conjStarAlgAut_uTorus_ancZ_x0 (hLy : 3 ≤ Ly) (hLxLy : Ly ≤ Lx) (i : ZMod Lx)
    (hi : i ≠ 0) : Unitary.conjStarAlgAut ℂ (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly) uTorus
      (ancZ ⟨(i, 0), Or.inr rfl⟩) = extEtaCol i :=
  (map_ancZ_of_extAut (by omega) (by omega) (Unitary.conjStarAlgAut ℂ _ uTorus).toAlgEquiv.toAlgHom
    (conjStarAlgAut_uTorus_extPlaquette hLy hLxLy)).2.1 i hi

/-- Image of the corner ancilla `ancZ ⟨(0, 0), Or.inl rfl⟩` under `uTorus` (SM I.A). -/
theorem conjStarAlgAut_uTorus_ancZ_00 (hLy : 3 ≤ Ly) (hLxLy : Ly ≤ Lx) :
    Unitary.conjStarAlgAut ℂ (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly) uTorus
      (ancZ ⟨(0, 0), Or.inl rfl⟩) = cornerSymmOp Lx Ly :=
  (map_ancZ_of_extAut (by omega) (by omega) (Unitary.conjStarAlgAut ℂ _ uTorus).toAlgEquiv.toAlgHom
    (conjStarAlgAut_uTorus_extPlaquette hLy hLxLy)).2.2

private lemma noncommProd_extEtaCol_eq_pauliXProd (S : Finset (ZMod Lx))
    (hS : (↑S : Set (ZMod Lx)).Pairwise (Function.onFun Commute fun i ↦ extEtaCol (Ly := Ly) i)) :
    S.noncommProd (fun i ↦ extEtaCol (Ly := Ly) i) hS =
      pauliXProd ((Finset.univ.filter (fun q : TorusSite Lx Ly ↦ q.1 ∈ S)).image physIdx) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
      rw [Finset.noncommProd_insert_of_notMem S i _ hS hi, ih (hS.mono (Finset.subset_insert i S)),
        extEtaCol_def, show Finset.univ.image (fun j : ZMod Ly ↦ physIdx (Lx := Lx) (i, j)) =
          (Finset.univ.image (fun j : ZMod Ly ↦ (i, j))).image physIdx from by
          rw [Finset.image_image]; rfl, pauliXProd_mul, symmDiff_image (physIdx_injective Lx Ly)]
      congr 2; ext ⟨a, b⟩; rcases eq_or_ne a i with rfl | ha
      · simp [Finset.mem_symmDiff, hi, Prod.ext_iff]
      · simp [Finset.mem_symmDiff, ha, ha.symm, Prod.ext_iff]

/-- Shifted corner symmetry operator as `extEtaRow 1 * ∏_{i ≠ 1} extEtaCol i`. -/
theorem cornerSymmOpShift_eq_etaProd :
    cornerSymmOpShift Lx Ly = extEtaRow (Lx := Lx) 1 *
      (Finset.univ.erase (1 : ZMod Lx)).noncommProd
        (fun i ↦ extEtaCol (Ly := Ly) i) (fun _ _ _ _ _ ↦ extEtaCol_comm _ _) := by
  let S₀ : Finset (TorusSite Lx Ly) := Finset.univ.filter (fun q ↦ q.1 ≠ 1 ∧ q.2 ≠ 1)
  have hS : S₀.noncommProd extX (fun _ _ _ _ _ ↦ extX_comm _ _) = pauliXProd (S₀.image physIdx) :=
    (Finset.noncommProd_congr rfl (fun q _ ↦ extX_def q) _).trans ((noncommProd_image S₀ physIdx
      (physIdx_injective Lx Ly) pauliXOp _).symm.trans (pauliXProd_eq_noncommProd _).symm)
  rw [cornerSymmOpShift_def, extX_def, ← pauliXProd_singleton, hS,
    ← Finset.image_singleton (f := physIdx) ((1 : ZMod Lx), (1 : ZMod Ly)), pauliXProd_mul,
    symmDiff_image (physIdx_injective Lx Ly), extEtaRow_def,
    show Finset.univ.image (fun i : ZMod Lx ↦ physIdx (Ly := Ly) (i, 1)) =
      (Finset.univ.image (fun i : ZMod Lx ↦ (i, (1 : ZMod Ly)))).image physIdx from by
      rw [Finset.image_image]; rfl,
    noncommProd_extEtaCol_eq_pauliXProd (Finset.univ.erase (1 : ZMod Lx))
      (fun _ _ _ _ _ ↦ extEtaCol_comm _ _), pauliXProd_mul,
    symmDiff_image (physIdx_injective Lx Ly)]
  congr 2; ext ⟨a, b⟩; rcases eq_or_ne a 1 with rfl | ha <;> rcases eq_or_ne b 1 with rfl | hb <;>
    simp [S₀, Finset.mem_symmDiff, Prod.ext_iff, ne_comm, *]

/-- Image of row ancilla `ancZ ⟨(0, j), Or.inl rfl⟩` (`j ≠ 0`) under `uTorusEM` (SM I.A). -/
theorem conjStarAlgAut_uTorusEM_ancZ_0y (hLy : 3 ≤ Ly) (hLxLy : Ly ≤ Lx) (j : ZMod Ly)
    (hj : j ≠ 0) : Unitary.conjStarAlgAut ℂ (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly) uTorusEM
      (ancZ ⟨(0, j), Or.inl rfl⟩) = extEtaRow (j + 1) := by
  rw [← row_prod_extPlaquette_eq_ancZ (by omega) (by omega) hj, extEtaRow_eq_noncommProd]
  exact (conj_noncommProd uTorusEM Finset.univ
      (fun i : ZMod Lx ↦ extPlaquette (Lx := Lx) (Ly := Ly) (i, j)) _).trans
    ((Finset.noncommProd_congr rfl (fun i _ ↦
      conjStarAlgAut_uTorusEM_extPlaquette hLy hLxLy (i, j)) _).trans (noncommProd_univ_shift
      (1 : ZMod Lx) (fun i ↦ extX (Lx := Lx) (Ly := Ly) (i, j + 1)) fun _ _ ↦ extX_comm _ _))

/-- Image of column ancilla `ancZ ⟨(i, 0), Or.inr rfl⟩` (`i ≠ 0`) under `uTorusEM` (SM I.A). -/
theorem conjStarAlgAut_uTorusEM_ancZ_x0 (hLy : 3 ≤ Ly) (hLxLy : Ly ≤ Lx) (i : ZMod Lx)
    (hi : i ≠ 0) : Unitary.conjStarAlgAut ℂ (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly) uTorusEM
      (ancZ ⟨(i, 0), Or.inr rfl⟩) = extEtaCol (i + 1) := by
  rw [← col_prod_extPlaquette_eq_ancZ (by omega) (by omega) hi, extEtaCol_eq_noncommProd]
  exact (conj_noncommProd uTorusEM Finset.univ
      (fun j : ZMod Ly ↦ extPlaquette (Lx := Lx) (Ly := Ly) (i, j)) _).trans
    ((Finset.noncommProd_congr rfl (fun j _ ↦
      conjStarAlgAut_uTorusEM_extPlaquette hLy hLxLy (i, j)) _).trans (noncommProd_univ_shift
      (1 : ZMod Ly) (fun j ↦ extX (Lx := Lx) (Ly := Ly) (i + 1, j)) fun _ _ ↦ extX_comm _ _))

/-- Image of the corner ancilla `ancZ ⟨(0, 0), Or.inl rfl⟩` under `uTorusEM` (SM I.A). -/
theorem conjStarAlgAut_uTorusEM_ancZ_00 (hLy : 3 ≤ Ly) (hLxLy : Ly ≤ Lx) :
    Unitary.conjStarAlgAut ℂ (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly) uTorusEM
      (ancZ ⟨(0, 0), Or.inl rfl⟩) = cornerSymmOpShift Lx Ly := by
  let e : TorusSite Lx Ly ≃ TorusSite Lx Ly := Equiv.addRight ((1 : ZMod Lx), (1 : ZMod Ly))
  have he : (Finset.univ.filter (fun q : TorusSite Lx Ly ↦ q.1 ≠ 0 ∧ q.2 ≠ 0)).image e =
      Finset.univ.filter (fun q : TorusSite Lx Ly ↦ q.1 ≠ 1 ∧ q.2 ≠ 1) := by
    ext p; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, e]
    exact ⟨fun ⟨q, ⟨h1, h2⟩, hq⟩ ↦ hq ▸ ⟨by simp [h1], by simp [h2]⟩,
      fun ⟨h1, h2⟩ ↦ ⟨p - (1, 1), ⟨sub_ne_zero.mpr h1, sub_ne_zero.mpr h2⟩, sub_add_cancel p _⟩⟩
  rw [← corner_prod_extPlaquette_eq_ancZ (by omega) (by omega), map_mul,
    conjStarAlgAut_uTorusEM_extPlaquette hLy hLxLy (0, 0),
    show ((0 : ZMod Lx), (0 : ZMod Ly)) + (1, 1) = (1, 1) by simp, cornerSymmOpShift_def]
  exact congrArg (extX (1, 1) * ·) ((conj_noncommProd uTorusEM _ extPlaquette _).trans <|
    (Finset.noncommProd_congr rfl (g := fun q ↦ extX (Lx := Lx) (Ly := Ly) (e q))
      (fun q _ ↦ conjStarAlgAut_uTorusEM_extPlaquette hLy hLxLy q) _).trans
      ((noncommProd_image _ e e.injective (extX (Lx := Lx) (Ly := Ly))
        (fun _ _ _ _ _ ↦ extX_comm _ _)).symm.trans
        (Finset.noncommProd_congr he (fun _ _ ↦ rfl) _)))

private lemma conj_uTorusEM_prod_extX_boundary (hLy : 3 ≤ Ly) (hLxLy : Ly ≤ Lx) {α : Type*}
    (S : Finset α) (f : α → TorusSite Lx Ly) (hf : ∀ a, (f a).1 = 0 ∨ (f a).2 = 0)
    (hbare : S.noncommProd (fun a ↦ barePlaquette (f a))
      (fun _ _ _ _ _ ↦ barePlaquette_comm _ _) = 1) :
    Unitary.conjStarAlgAut ℂ (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly) uTorusEM
        (S.noncommProd (fun a ↦ extX (f a)) (fun _ _ _ _ _ ↦ extX_comm _ _)) =
      S.noncommProd (fun a ↦ ancZ ⟨f a, hf a⟩) (fun _ _ _ _ _ ↦ ancZ_comm _ _) := by
  have hc := (conj_noncommProd uTorusEM S (fun a ↦ extX (Lx := Lx) (Ly := Ly) (f a))
    (fun _ _ _ _ _ ↦ extX_comm _ _)).trans (Finset.noncommProd_congr (rfl : S = S)
      (g := (fun a ↦ extBarePlaquette (f a)) * fun a ↦ ancZ ⟨f a, hf a⟩) (fun a _ ↦
        (conjStarAlgAut_uTorusEM_extX hLy hLxLy (f a)).trans (extPlaquette_of_mem (hf a)))
      (fun _ _ _ _ _ ↦ (extX_comm _ _).map _))
  have hs := Finset.noncommProd_mul_distrib (s := S) (fun a ↦ extBarePlaquette (f a))
    (fun a ↦ ancZ ⟨f a, hf a⟩) (fun _ _ _ _ _ ↦ extBarePlaquette_comm _ _)
    (fun _ _ _ _ _ ↦ ancZ_comm _ _)
    (fun x _ y _ _ ↦ (extBarePlaquette_comm_ancZ (f y) ⟨f x, hf x⟩).symm)
  have hb := (Finset.noncommProd_congr (rfl : S = S)
    (fun a _ ↦ (physLift_barePlaquette (f a)).symm)
    (fun _ _ _ _ _ ↦ extBarePlaquette_comm _ _)).trans ((Finset.map_noncommProd S
      (fun a ↦ barePlaquette (Lx := Lx) (Ly := Ly) (f a))
      (fun _ _ _ _ _ ↦ barePlaquette_comm _ _) (physLift Lx Ly)).symm.trans
      (by rw [hbare, map_one]))
  exact hc.trans (hs.trans (by rw [hb, one_mul]))

/-- Image of `extEtaRow j` under `uTorusEM`. -/
theorem conjStarAlgAut_uTorusEM_extEtaRow (hLy : 3 ≤ Ly) (hLxLy : Ly ≤ Lx) (j : ZMod Ly) :
    Unitary.conjStarAlgAut ℂ (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly) uTorusEM (extEtaRow j) =
      if j = 0 then Finset.univ.noncommProd (fun i : ZMod Lx ↦ ancZ ⟨(i, 0), Or.inr rfl⟩)
          (fun _ _ _ _ _ ↦ ancZ_comm _ _)
      else ancZ ⟨(0, j), Or.inl rfl⟩ := by
  by_cases hj : j = 0
  · subst hj; rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), extEtaRow_eq_noncommProd]
    exact conj_uTorusEM_prod_extX_boundary hLy hLxLy Finset.univ (fun i : ZMod Lx ↦ (i, 0))
      (fun _ ↦ Or.inr rfl) (prod_barePlaquette_row_eq_one (by omega) (by omega) 0)
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj), ← conjStarAlgAut_uTorus_ancZ_0y hLy hLxLy j hj,
      uTorusEM_def, conjStarAlgAut_star_conj]

/-- Image of `extEtaCol i` under `uTorusEM`. -/
theorem conjStarAlgAut_uTorusEM_extEtaCol (hLy : 3 ≤ Ly) (hLxLy : Ly ≤ Lx) (i : ZMod Lx) :
    Unitary.conjStarAlgAut ℂ (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly) uTorusEM (extEtaCol i) =
      if i = 0 then Finset.univ.noncommProd (fun j : ZMod Ly ↦ ancZ ⟨(0, j), Or.inl rfl⟩)
          (fun _ _ _ _ _ ↦ ancZ_comm _ _)
      else ancZ ⟨(i, 0), Or.inr rfl⟩ := by
  by_cases hi : i = 0
  · subst hi; rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), extEtaCol_eq_noncommProd]
    exact conj_uTorusEM_prod_extX_boundary hLy hLxLy Finset.univ (fun j : ZMod Ly ↦ (0, j))
      (fun _ ↦ Or.inl rfl) (prod_barePlaquette_col_eq_one (by omega) (by omega) 0)
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi), ← conjStarAlgAut_uTorus_ancZ_x0 hLy hLxLy i hi,
      uTorusEM_def, conjStarAlgAut_star_conj]

/-- Squared duality `uTorusEM * uTorusEM` on row ancillas `ancZ ⟨(0, j), Or.inl rfl⟩` (`j ≠ 0`). -/
theorem conjStarAlgAut_uTorusEM_sq_ancZ_0y (hLy : 3 ≤ Ly) (hLxLy : Ly ≤ Lx) (j : ZMod Ly)
    (hj : j ≠ 0) :
    Unitary.conjStarAlgAut ℂ (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly) (uTorusEM * uTorusEM)
      (ancZ ⟨(0, j), Or.inl rfl⟩) = if j = -1 then
        Finset.univ.noncommProd (fun i : ZMod Lx ↦ ancZ ⟨(i, 0), Or.inr rfl⟩)
          (fun _ _ _ _ _ ↦ ancZ_comm _ _)
      else ancZ ⟨(0, j + 1), Or.inl rfl⟩ := by
  rw [conjStarAlgAut_mul_apply, conjStarAlgAut_uTorusEM_ancZ_0y hLy hLxLy j hj,
    conjStarAlgAut_uTorusEM_extEtaRow hLy hLxLy (j + 1)]; simp only [add_eq_zero_iff_eq_neg]

/-- Squared duality `uTorusEM * uTorusEM` on column ancillas `ancZ ⟨(i, 0), Or.inr rfl⟩` (`i ≠ 0`),
repairing the SM I.A.1 boundary column typo. -/
theorem conjStarAlgAut_uTorusEM_sq_ancZ_x0 (hLy : 3 ≤ Ly) (hLxLy : Ly ≤ Lx) (i : ZMod Lx)
    (hi : i ≠ 0) :
    Unitary.conjStarAlgAut ℂ (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly) (uTorusEM * uTorusEM)
      (ancZ ⟨(i, 0), Or.inr rfl⟩) = if i = -1 then
        Finset.univ.noncommProd (fun j : ZMod Ly ↦ ancZ ⟨(0, j), Or.inl rfl⟩)
          (fun _ _ _ _ _ ↦ ancZ_comm _ _)
      else ancZ ⟨(i + 1, 0), Or.inr rfl⟩ := by
  rw [conjStarAlgAut_mul_apply, conjStarAlgAut_uTorusEM_ancZ_x0 hLy hLxLy i hi,
    conjStarAlgAut_uTorusEM_extEtaCol hLy hLxLy (i + 1)]; simp only [add_eq_zero_iff_eq_neg]

/-- Squared duality `uTorusEM * uTorusEM` on the corner ancilla (SM I.A.1). -/
theorem conjStarAlgAut_uTorusEM_sq_ancZ_00 (hLy : 3 ≤ Ly) (hLxLy : Ly ≤ Lx) :
    Unitary.conjStarAlgAut ℂ (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly) (uTorusEM * uTorusEM)
      (ancZ ⟨(0, 0), Or.inl rfl⟩) =
      ancZ ⟨(0, 0), Or.inl rfl⟩ *
        ((Finset.univ.erase (0 : ZMod Lx)).erase 1).noncommProd
          (fun i ↦ ancZ ⟨(i, 0), Or.inr rfl⟩) (fun _ _ _ _ _ ↦ ancZ_comm _ _) *
        ((Finset.univ.erase (0 : ZMod Ly)).erase 1).noncommProd
          (fun j ↦ ancZ ⟨(0, j), Or.inl rfl⟩) (fun _ _ _ _ _ ↦ ancZ_comm _ _) := by
  have hx1 : (1 : ZMod Lx) ≠ 0 := by
    simpa using zmod_natCast_ne_zero (n := Lx) (k := 1) le_rfl (by omega)
  have hy1 : (1 : ZMod Ly) ≠ 0 := by
    simpa using zmod_natCast_ne_zero (n := Ly) (k := 1) le_rfl (by omega)
  let Px := ((Finset.univ.erase (0 : ZMod Lx)).erase 1).noncommProd
    (fun i ↦ ancZ (Ly := Ly) ⟨(i, 0), Or.inr rfl⟩) (fun _ _ _ _ _ ↦ ancZ_comm _ _)
  let Py := ((Finset.univ.erase (0 : ZMod Ly)).erase 1).noncommProd
    (fun j ↦ ancZ (Lx := Lx) ⟨(0, j), Or.inl rfl⟩) (fun _ _ _ _ _ ↦ ancZ_comm _ _)
  have hcolSplit := (Finset.mul_noncommProd_erase (Finset.univ.erase (1 : ZMod Lx))
    (Finset.mem_erase.mpr ⟨hx1.symm, Finset.mem_univ _⟩) (fun i ↦ extEtaCol (Ly := Ly) i)
    (fun _ _ _ _ _ ↦ extEtaCol_comm _ _)).symm.trans (congrArg _ (Finset.noncommProd_congr
      (by ext; simp only [Finset.mem_erase]; tauto : (Finset.univ.erase (1 : ZMod Lx)).erase 0 =
        (Finset.univ.erase (0 : ZMod Lx)).erase 1) (fun _ _ ↦ rfl) _))
  have hySplit := (Finset.mul_noncommProd_erase Finset.univ (Finset.mem_univ (0 : ZMod Ly))
    (fun j ↦ ancZ (Lx := Lx) ⟨(0, j), Or.inl rfl⟩) (fun _ _ _ _ _ ↦ ancZ_comm _ _)).symm.trans
    (congrArg _ (Finset.mul_noncommProd_erase (Finset.univ.erase (0 : ZMod Ly))
      (Finset.mem_erase.mpr ⟨hy1, Finset.mem_univ _⟩)
      (fun j ↦ ancZ (Lx := Lx) ⟨(0, j), Or.inl rfl⟩) (fun _ _ _ _ _ ↦ ancZ_comm _ _)).symm)
  have hrest : Unitary.conjStarAlgAut ℂ (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly) uTorusEM
      (((Finset.univ.erase (0 : ZMod Lx)).erase 1).noncommProd
        (fun i ↦ extEtaCol (Ly := Ly) i) (fun _ _ _ _ _ ↦ extEtaCol_comm _ _)) = Px :=
    (conj_noncommProd uTorusEM _ _ _).trans (Finset.noncommProd_congr rfl (fun i hi ↦ by
      rw [conjStarAlgAut_uTorusEM_extEtaCol hLy hLxLy i, ite_eq_right_iff.mpr (fun h ↦
        absurd h (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1)]) _)
  rw [conjStarAlgAut_mul_apply, conjStarAlgAut_uTorusEM_ancZ_00 hLy hLxLy,
    cornerSymmOpShift_eq_etaProd, hcolSplit, map_mul, map_mul, hrest,
    conjStarAlgAut_uTorusEM_extEtaRow hLy hLxLy 1, ite_eq_right_iff.mpr (fun h ↦ absurd h hy1),
    conjStarAlgAut_uTorusEM_extEtaCol hLy hLxLy 0, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
    hySplit]
  change (ancZ (Lx := Lx) (Ly := Ly) ⟨(0, 1), Or.inl rfl⟩ *
      (ancZ ⟨(0, 0), Or.inl rfl⟩ * (ancZ ⟨(0, 1), Or.inl rfl⟩ * Py))) * Px =
    ancZ ⟨(0, 0), Or.inl rfl⟩ * Px * Py
  rw [← mul_assoc (ancZ ⟨(0, 1), Or.inl rfl⟩), (ancZ_comm (⟨(0, 1), Or.inl rfl⟩ :
    BoundarySite Lx Ly) ⟨(0, 0), Or.inl rfl⟩).eq, mul_assoc (ancZ ⟨(0, 0), Or.inl rfl⟩),
    ← mul_assoc (ancZ ⟨(0, 1), Or.inl rfl⟩), ancZ_mul_self, one_mul, mul_assoc _ Py Px,
    (commute_noncommProd _ _ _ _ _ _ fun _ _ _ _ ↦ ancZ_comm _ _ : Commute Py Px).eq, ← mul_assoc]

end AncillaAndSquaredDualities

section ProjectorIdentities

variable {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]

private lemma noncommProd_ancZFactor_apply {α : Type*} (S : Finset α)
    (f : α → BoundarySite Lx Ly) (p : α → Bool)
    (hcomm : (↑S : Set α).Pairwise (Function.onFun Commute
      fun a ↦ (1 / 2 : ℂ) • (1 + (if p a then (-1 : ℂ) else 1) • ancZ (f a))))
    (ψ : extSpace Lx Ly) (x : Fin (Lx * Ly + (Lx + Ly - 1)) → Bool) :
    ((S.noncommProd (fun a ↦ (1 / 2 : ℂ) • (1 + (if p a then (-1 : ℂ) else 1) • ancZ (f a)))
        hcomm) ψ).ofLp x = if ∀ a ∈ S, x (ancIdx (f a)) = p a then ψ.ofLp x else 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [Finset.noncommProd_empty]; simp
  | insert a S ha ih =>
      have hcomm' := hcomm.mono (Finset.coe_subset.mpr (Finset.subset_insert a S))
      rw [Finset.noncommProd_insert_of_notMem S a _ hcomm ha, mul_apply_eq_comp]
      have hw : (ancZ (f a) ((S.noncommProd _ hcomm') ψ)).ofLp x =
          (bitSpin (x (ancIdx (f a))) : ℂ) * ((S.noncommProd _ hcomm') ψ).ofLp x := by
        rw [ancZ_def, pauliZOp_apply]
      simp only [LinearMap.smul_apply, LinearMap.add_apply, one_apply_eq_self, PiLp.smul_apply,
        PiLp.add_apply, smul_eq_mul, hw, ih hcomm']
      by_cases hS : ∀ b ∈ S, x (ancIdx (f b)) = p b
      · simp only [Finset.forall_mem_insert, eq_true hS, and_true, ↓reduceIte]
        cases x (ancIdx (f a)) <;> cases p a <;> simp <;> ring
      · simp only [Finset.forall_mem_insert, eq_false hS, and_false, ↓reduceIte, mul_zero,
          add_zero]

private lemma alg_commute_half {A : Type*} [Ring A] [Algebra ℂ A] {a b : A} (h : Commute a b) :
    Commute ((1 / 2 : ℂ) • (1 + a)) ((1 / 2 : ℂ) • (1 + b)) :=
  ((Commute.one_left _).add_left ((Commute.one_right _).add_right h)).smul_left _ |>.smul_right _

private lemma conj_erase_zero_half_shift {n : ℕ} [NeZero n] {A : Type*} [Ring A]
    [StarRing A] [Algebra ℂ A] (u : unitary A) (a : ZMod n) (f g : ZMod n → A)
    (hf : ∀ x y, Commute (f x) (f y)) (hg : ∀ x y, Commute (g x) (g y))
    (hfg : ∀ k : ZMod n, k ≠ 0 → Unitary.conjStarAlgAut ℂ A u (f k) = g (k + a)) :
    Unitary.conjStarAlgAut ℂ A u ((Finset.univ.erase (0 : ZMod n)).noncommProd
        (fun k ↦ (1 / 2 : ℂ) • (1 + f k)) (fun _ _ _ _ _ ↦ alg_commute_half (hf _ _))) =
      (Finset.univ.erase a).noncommProd (fun k ↦ (1 / 2 : ℂ) • (1 + g k))
        (fun _ _ _ _ _ ↦ alg_commute_half (hg _ _)) := by
  let e : ZMod n ≃ ZMod n := Equiv.addRight a
  have he : (Finset.univ.erase (0 : ZMod n)).image e = Finset.univ.erase a := by
    ext k; simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true, e]
    exact ⟨fun ⟨m, hm, h⟩ ↦ h ▸ by simpa using hm,
      fun hk ↦ ⟨k - a, sub_ne_zero.mpr hk, sub_add_cancel k a⟩⟩
  refine (conj_noncommProd u _ _ _).trans ((Finset.noncommProd_congr rfl
    (g := fun k ↦ (1 / 2 : ℂ) • (1 + g (e k))) (fun k hk ↦ by
      rw [map_smul, map_add, map_one, hfg k (Finset.mem_erase.mp hk).1]; rfl) _).trans
    ((noncommProd_image _ e e.injective (fun k ↦ (1 / 2 : ℂ) • (1 + g k))
      (fun _ _ _ _ _ ↦ alg_commute_half (hg _ _))).symm.trans
      (Finset.noncommProd_congr he (fun _ _ ↦ rfl) _)))

private lemma noncommProd_mul_noncommProd_half {α A : Type*} [Ring A] [Algebra ℂ A]
    (S : Finset α) (f : α → A) (hcomm : ∀ a b, Commute (f a) (f b)) (hsq : ∀ a, f a * f a = 1) :
    S.noncommProd f (fun _ _ _ _ _ ↦ hcomm _ _) *
        S.noncommProd (fun x ↦ (1 / 2 : ℂ) • (1 + f x))
          (fun _ _ _ _ _ ↦ alg_commute_half (hcomm _ _)) =
      S.noncommProd (fun x ↦ (1 / 2 : ℂ) • (1 + f x))
        (fun _ _ _ _ _ ↦ alg_commute_half (hcomm _ _)) := by
  classical
  let P := S.noncommProd (fun x ↦ (1 / 2 : ℂ) • (1 + f x))
    (fun _ _ _ _ _ ↦ alg_commute_half (hcomm _ _))
  refine Finset.noncommProd_induction S f (fun _ _ _ _ _ ↦ hcomm _ _) (fun M ↦ M * P = P)
    (fun _ _ hA hB ↦ by rw [mul_assoc, hB, hA]) (one_mul P) fun a ha ↦ ?_
  dsimp only [P]
  rw [← Finset.mul_noncommProd_erase S ha _ (fun _ _ _ _ _ ↦ alg_commute_half (hcomm _ _)),
    ← mul_assoc]; congr 1; rw [Algebra.mul_smul_comm, mul_add, mul_one, hsq a, add_comm]

private lemma projPlus_eq_split :
    projPlus Lx Ly =
      ((1 / 2 : ℂ) • (1 + ancZ (Lx := Lx) (Ly := Ly) ⟨(0, 0), Or.inl rfl⟩)) *
      (Finset.univ.erase (0 : ZMod Ly)).noncommProd
        (fun j ↦ (1 / 2 : ℂ) • (1 + ancZ (Lx := Lx) ⟨(0, j), Or.inl rfl⟩))
        (fun _ _ _ _ _ ↦ alg_commute_half (ancZ_comm _ _)) *
      (Finset.univ.erase (0 : ZMod Lx)).noncommProd
        (fun i ↦ (1 / 2 : ℂ) • (1 + ancZ (Ly := Ly) ⟨(i, 0), Or.inr rfl⟩))
        (fun _ _ _ _ _ ↦ alg_commute_half (ancZ_comm _ _)) := by
  ext ψ x
  have hplus : ∀ {α : Type} (S : Finset α) (f : α → BoundarySite Lx Ly) (φ : extSpace Lx Ly),
      ((S.noncommProd (fun a ↦ (1 / 2 : ℂ) • (1 + ancZ (f a)))
          (fun _ _ _ _ _ ↦ alg_commute_half (ancZ_comm _ _))) φ).ofLp x =
        if ∀ a ∈ S, x (ancIdx (f a)) = false then φ.ofLp x else 0 := fun S f φ ↦ by
    simpa using noncommProd_ancZFactor_apply S f (fun _ ↦ false)
      (fun _ _ _ _ _ ↦ alg_commute_half (by simp [ancZ_comm])) φ x
  have h00 : ∀ φ : extSpace Lx Ly,
      (((1 / 2 : ℂ) • (1 + ancZ (Lx := Lx) (Ly := Ly) ⟨(0, 0), Or.inl rfl⟩)) φ).ofLp x =
        if x (ancIdx ⟨(0, 0), Or.inl rfl⟩) = false then φ.ofLp x else 0 := fun φ ↦ by
    rw [ancZ_def, ← pauliZPlusProjector_eq_half_one_add, pauliZPlusProjector_apply]
    cases x (ancIdx ⟨(0, 0), Or.inl rfl⟩) <;> simp
  have hall : (∀ s : BoundarySite Lx Ly, x (ancIdx s) = false) ↔
      x (ancIdx ⟨(0, 0), Or.inl rfl⟩) = false ∧
      (∀ j ∈ Finset.univ.erase (0 : ZMod Ly), x (ancIdx ⟨(0, j), Or.inl rfl⟩) = false) ∧
      (∀ i ∈ Finset.univ.erase (0 : ZMod Lx), x (ancIdx ⟨(i, 0), Or.inr rfl⟩) = false) :=
    ⟨fun h ↦ ⟨h _, fun _ _ ↦ h _, fun _ _ ↦ h _⟩, fun ⟨h0, hy, hx⟩ ⟨⟨i, j⟩, hij⟩ ↦ by
      rcases eq_or_ne i 0 with rfl | hi <;> rcases eq_or_ne j 0 with rfl | hj <;>
        first | exact h0 | exact hy j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩) |
          exact hx i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩) |
          exact absurd (hij.resolve_left hi) hj⟩
  rw [projPlus_apply, mul_apply_eq_comp, mul_apply_eq_comp, h00, hplus, hplus]; simp only [hall]
  split_ifs <;> first | rfl | (exfalso; tauto)

private lemma half_etaProd_eq_projEta (r₀ : ZMod Ly) (c₀ : ZMod Lx) :
    ((1 / 2 : ℂ) • (1 + extEtaRow (Lx := Lx) r₀ *
        (Finset.univ.erase c₀).noncommProd (fun i ↦ extEtaCol (Ly := Ly) i)
          (fun _ _ _ _ _ ↦ extEtaCol_comm _ _))) *
      (Finset.univ.erase r₀).noncommProd (fun j ↦ (1 / 2 : ℂ) • (1 + extEtaRow (Lx := Lx) j))
        (fun _ _ _ _ _ ↦ alg_commute_half (extEtaRow_comm _ _)) *
      (Finset.univ.erase c₀).noncommProd (fun i ↦ (1 / 2 : ℂ) • (1 + extEtaCol (Ly := Ly) i))
        (fun _ _ _ _ _ ↦ alg_commute_half (extEtaCol_comm _ _)) = projEta Lx Ly := by
  let fR := fun j : ZMod Ly ↦ (1 / 2 : ℂ) • (1 + extEtaRow (Lx := Lx) j)
  let fC := fun i : ZMod Lx ↦ (1 / 2 : ℂ) • (1 + extEtaCol (Ly := Ly) i)
  let Pw := (Finset.univ.erase r₀).noncommProd fR
    (fun _ _ _ _ _ ↦ alg_commute_half (extEtaRow_comm _ _))
  let Qc := (Finset.univ.erase c₀).noncommProd fC
    (fun _ _ _ _ _ ↦ alg_commute_half (extEtaCol_comm _ _))
  let Pa := Finset.univ.noncommProd fR (fun _ _ _ _ _ ↦ alg_commute_half (extEtaRow_comm _ _))
  let C := (Finset.univ.erase c₀).noncommProd (fun i ↦ extEtaCol (Ly := Ly) i)
    (fun _ _ _ _ _ ↦ extEtaCol_comm _ _)
  have hCPcol : C * Qc = Qc :=
    noncommProd_mul_noncommProd_half _ _ extEtaCol_comm extEtaCol_mul_self
  have hC_comm : ∀ S : Finset (ZMod Ly), Commute C (S.noncommProd fR
      (fun _ _ _ _ _ ↦ alg_commute_half (extEtaRow_comm _ _))) := fun S ↦
    commute_noncommProd _ _ _ _ _ _ fun i _ j _ ↦
      Commute.smul_right ((Commute.one_right _).add_right (extEtaRow_comm_extEtaCol j i).symm) _
  have hfull := (Finset.mul_noncommProd_erase Finset.univ (Finset.mem_univ c₀)
    (fun i ↦ extEtaCol (Ly := Ly) i) (fun _ _ _ _ _ ↦ extEtaCol_comm _ _)).symm
  rw [← prod_extEtaRow_eq_prod_extEtaCol] at hfull
  have heta : extEtaCol (Ly := Ly) c₀ * (Pa * Qc) = Pa * Qc := by
    conv_lhs => rw [← hCPcol, ← mul_assoc Pa, (hC_comm _).symm.eq, ← mul_assoc, ← mul_assoc]
    rw [← hfull, noncommProd_mul_noncommProd_half (Finset.univ : Finset (ZMod Ly))
      (extEtaRow (Lx := Lx)) extEtaRow_comm extEtaRow_mul_self]
  have hcomm1R : Commute Pa (fC c₀) := (Finset.noncommProd_commute Finset.univ fR _ _
    fun j _ ↦ (alg_commute_half (extEtaRow_comm_extEtaCol j c₀)).symm).symm
  rw [mul_assoc _ Pw Qc, show ((1 / 2 : ℂ) • (1 + extEtaRow (Lx := Lx) r₀ * C)) * (Pw * Qc) =
      fR r₀ * (Pw * Qc) by rw [Algebra.smul_mul_assoc, add_mul, one_mul, mul_assoc, ← mul_assoc C,
      (hC_comm _).eq, mul_assoc Pw, hCPcol, Algebra.smul_mul_assoc, add_mul, one_mul], ← mul_assoc,
    show fR r₀ * Pw = Pa from Finset.mul_noncommProd_erase Finset.univ (Finset.mem_univ r₀) fR _,
    show Pa * Qc = fC c₀ * (Pa * Qc) by
      rw [Algebra.smul_mul_assoc, add_mul, one_mul, heta, ← two_smul ℂ _, smul_smul]; norm_num,
    ← mul_assoc, ← hcomm1R.eq, mul_assoc Pa, show fC c₀ * Qc = Finset.univ.noncommProd fC
      (fun _ _ _ _ _ ↦ alg_commute_half (extEtaCol_comm _ _)) from
      Finset.mul_noncommProd_erase Finset.univ (Finset.mem_univ c₀) fC _, projEta_def]

private lemma conj_projPlus_eq_projEta (u : unitary (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly))
    (r₀ : ZMod Ly) (c₀ : ZMod Lx)
    (h00 : Unitary.conjStarAlgAut ℂ (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly) u
        (ancZ ⟨(0, 0), Or.inl rfl⟩) = extEtaRow (Lx := Lx) r₀ *
      (Finset.univ.erase c₀).noncommProd (fun i ↦ extEtaCol (Ly := Ly) i)
        (fun _ _ _ _ _ ↦ extEtaCol_comm _ _))
    (hrow : ∀ j : ZMod Ly, j ≠ 0 →
      Unitary.conjStarAlgAut ℂ (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly) u
        (ancZ ⟨(0, j), Or.inl rfl⟩) = extEtaRow (j + r₀))
    (hcol : ∀ i : ZMod Lx, i ≠ 0 →
      Unitary.conjStarAlgAut ℂ (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly) u
        (ancZ ⟨(i, 0), Or.inr rfl⟩) = extEtaCol (i + c₀)) :
    Unitary.conjStarAlgAut ℂ (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly) u (projPlus Lx Ly) =
      projEta Lx Ly := by
  rw [projPlus_eq_split, map_mul, map_mul,
    conj_erase_zero_half_shift u r₀ (fun j ↦ ancZ (Lx := Lx) ⟨(0, j), Or.inl rfl⟩)
      (extEtaRow (Lx := Lx)) (fun _ _ ↦ ancZ_comm _ _) (fun _ _ ↦ extEtaRow_comm _ _) hrow,
    conj_erase_zero_half_shift u c₀ (fun i ↦ ancZ (Ly := Ly) ⟨(i, 0), Or.inr rfl⟩)
      (extEtaCol (Ly := Ly)) (fun _ _ ↦ ancZ_comm _ _) (fun _ _ ↦ extEtaCol_comm _ _) hcol,
    map_smul, map_add, map_one, h00]
  exact half_etaProd_eq_projEta r₀ c₀

/-- Dual projector identity under `uTorusEM`: `uTorusEM` maps `projPlus` to `projEta`. -/
theorem conjStarAlgAut_uTorusEM_projPlus (hLy : 3 ≤ Ly) (hLxLy : Ly ≤ Lx) :
    Unitary.conjStarAlgAut ℂ (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly) uTorusEM (projPlus Lx Ly) =
      projEta Lx Ly :=
  conj_projPlus_eq_projEta uTorusEM 1 1
    ((conjStarAlgAut_uTorusEM_ancZ_00 hLy hLxLy).trans cornerSymmOpShift_eq_etaProd)
    (conjStarAlgAut_uTorusEM_ancZ_0y hLy hLxLy) (conjStarAlgAut_uTorusEM_ancZ_x0 hLy hLxLy)

/-- Dual projector identity under `uTorus`: `uTorus` maps `projEta` to `projPlus`. -/
theorem conjStarAlgAut_uTorus_projEta (hLy : 3 ≤ Ly) (hLxLy : Ly ≤ Lx) :
    Unitary.conjStarAlgAut ℂ (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly) uTorus (projEta Lx Ly) =
      projPlus Lx Ly := by
  rw [← conjStarAlgAut_uTorusEM_projPlus hLy hLxLy, uTorusEM_def, ← conjStarAlgAut_mul_apply,
    Unitary.mul_star_self, map_one]; rfl

/-- Reverse dual projector identity under `uTorus`: `uTorus` maps `projPlus` to `projEta`. -/
theorem conjStarAlgAut_uTorus_projPlus (hLy : 3 ≤ Ly) (hLxLy : Ly ≤ Lx) :
    Unitary.conjStarAlgAut ℂ (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly) uTorus (projPlus Lx Ly) =
      projEta Lx Ly :=
  conj_projPlus_eq_projEta uTorus 0 0
    ((conjStarAlgAut_uTorus_ancZ_00 hLy hLxLy).trans cornerSymmOp_eq_etaProd)
    (fun j hj ↦ (conjStarAlgAut_uTorus_ancZ_0y hLy hLxLy j hj).trans (by rw [add_zero]))
    (fun i hi ↦ (conjStarAlgAut_uTorus_ancZ_x0 hLy hLxLy i hi).trans (by rw [add_zero]))

/-- Reverse dual projector identity under `uTorusEM`: `uTorusEM` maps `projEta` to `projPlus`. -/
theorem conjStarAlgAut_uTorusEM_projEta (hLy : 3 ≤ Ly) (hLxLy : Ly ≤ Lx) :
    Unitary.conjStarAlgAut ℂ (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly) uTorusEM (projEta Lx Ly) =
      projPlus Lx Ly := by
  rw [← conjStarAlgAut_uTorus_projPlus hLy hLxLy, uTorusEM_def, conjStarAlgAut_star_conj]

/-- Squared duality `uTorusEM * uTorusEM` fixes `projPlus Lx Ly`. -/
theorem conjStarAlgAut_uTorusEM_sq_projPlus (hLy : 3 ≤ Ly) (hLxLy : Ly ≤ Lx) :
    Unitary.conjStarAlgAut ℂ (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly) (uTorusEM * uTorusEM)
      (projPlus Lx Ly) = projPlus Lx Ly := by
  rw [conjStarAlgAut_mul_apply, conjStarAlgAut_uTorusEM_projPlus hLy hLxLy,
    conjStarAlgAut_uTorusEM_projEta hLy hLxLy]

/-- Squared duality `uTorus * uTorus` fixes `projPlus Lx Ly`. -/
theorem conjStarAlgAut_uTorus_sq_projPlus (hLy : 3 ≤ Ly) (hLxLy : Ly ≤ Lx) :
    Unitary.conjStarAlgAut ℂ (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly) (uTorus * uTorus)
      (projPlus Lx Ly) = projPlus Lx Ly := by
  rw [conjStarAlgAut_mul_apply, conjStarAlgAut_uTorus_projPlus hLy hLxLy,
    conjStarAlgAut_uTorus_projEta hLy hLxLy]

end ProjectorIdentities

section TorusDxDFusion

lemma torusAncProjFactor_comm {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]
    (a : Finset (BoundarySite Lx Ly)) (s₁ s₂ : BoundarySite Lx Ly) :
    Commute ((1 / 2 : ℂ) • (1 + (if s₁ ∈ a then (-1 : ℂ) else 1) • ancZ s₁))
      ((1 / 2 : ℂ) • (1 + (if s₂ ∈ a then (-1 : ℂ) else 1) • ancZ s₂)) :=
  alg_commute_half (((ancZ_comm s₁ s₂).smul_left _).smul_right _)

/-- Boundary ancilla twist-sector projector $\widehat P_a$ on `extSpace Lx Ly` (`eq:D-fusion`). -/
noncomputable def torusAncSectorProj (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (a : Finset (BoundarySite Lx Ly)) : extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly :=
  Finset.univ.noncommProd
    (fun s : BoundarySite Lx Ly ↦ (1 / 2 : ℂ) • (1 + (if s ∈ a then (-1 : ℂ) else 1) • ancZ s))
    (fun s₁ _ s₂ _ _ ↦ torusAncProjFactor_comm a s₁ s₂)
lemma torusAncSectorProj_def (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (a : Finset (BoundarySite Lx Ly)) :
    torusAncSectorProj Lx Ly a = Finset.univ.noncommProd
      (fun s : BoundarySite Lx Ly ↦ (1 / 2 : ℂ) • (1 + (if s ∈ a then (-1 : ℂ) else 1) • ancZ s))
      (fun s₁ _ s₂ _ _ ↦ torusAncProjFactor_comm a s₁ s₂) := by rfl

@[simp, grind =] lemma torusAncSectorProj_apply (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (a : Finset (BoundarySite Lx Ly)) (ψ : extSpace Lx Ly)
    (x : Fin (Lx * Ly + (Lx + Ly - 1)) → Bool) :
    (torusAncSectorProj Lx Ly a ψ).ofLp x =
      if ∀ s : BoundarySite Lx Ly, x (ancIdx s) = decide (s ∈ a) then ψ.ofLp x else 0 := by
  rw [torusAncSectorProj_def]
  simpa using noncommProd_ancZFactor_apply Finset.univ id (fun s ↦ decide (s ∈ a))
    (fun s₁ _ s₂ _ _ ↦ by simpa using torusAncProjFactor_comm a s₁ s₂) ψ x

@[simp] lemma torusAncSectorProj_empty (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] :
    torusAncSectorProj Lx Ly ∅ = projPlus Lx Ly := by
  ext ψ x; simp [torusAncSectorProj_apply, projPlus_apply]

lemma star_torusAncSectorProj (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (a : Finset (BoundarySite Lx Ly)) :
    star (torusAncSectorProj Lx Ly a) = torusAncSectorProj Lx Ly a := by
  rw [LinearMap.star_eq_adjoint]; symm; rw [LinearMap.eq_adjoint_iff]; intro ψ φ
  simp only [PiLp.inner_apply, RCLike.inner_apply, torusAncSectorProj_apply]
  refine Finset.sum_congr rfl fun x _ ↦ ?_; split_ifs <;> simp

lemma torusAncSectorProj_mul_torusAncSectorProj (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (a b : Finset (BoundarySite Lx Ly)) :
    torusAncSectorProj Lx Ly a * torusAncSectorProj Lx Ly b =
      if a = b then torusAncSectorProj Lx Ly a else 0 := by
  ext ψ x; simp only [mul_apply_eq_comp]
  by_cases hab : a = b
  · subst hab; simp only [↓reduceIte, torusAncSectorProj_apply]; split_ifs <;> rfl
  · simp only [hab, ↓reduceIte, LinearMap.zero_apply, PiLp.zero_apply, torusAncSectorProj_apply]
    split_ifs with ha hb
    · exact absurd (Finset.ext fun s ↦ decide_eq_decide.mp ((ha s).symm.trans (hb s))) hab
    all_goals rfl

@[simp] lemma torusAncSectorProj_mul_self (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (a : Finset (BoundarySite Lx Ly)) :
    torusAncSectorProj Lx Ly a * torusAncSectorProj Lx Ly a = torusAncSectorProj Lx Ly a := by
  simp [torusAncSectorProj_mul_torusAncSectorProj]

/-- Resolution of the identity across all $2^{L_x + L_y - 1}$ ancilla twist sectors. -/
theorem sum_torusAncSectorProj (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] :
    ∑ a : Finset (BoundarySite Lx Ly), torusAncSectorProj Lx Ly a = 1 := by
  classical
  ext ψ x
  have hsum : ∀ (S : Finset (Finset (BoundarySite Lx Ly)))
      (F : Finset (BoundarySite Lx Ly) → extSpace Lx Ly),
      (∑ a ∈ S, F a).ofLp x = ∑ a ∈ S, (F a).ofLp x := fun S F ↦ by
    induction S using Finset.induction_on with | empty => simp | insert a S ha ih => simp [ha, ih]
  simp only [LinearMap.sum_apply, hsum, torusAncSectorProj_apply, one_apply_eq_self]
  let a₀ : Finset (BoundarySite Lx Ly) := Finset.univ.filter (fun s ↦ x (ancIdx s) = true)
  have ha₀ : ∀ s : BoundarySite Lx Ly, x (ancIdx s) = decide (s ∈ a₀) := fun s ↦ by
    cases hxs : x (ancIdx s) <;> simp [a₀, hxs]
  rw [Finset.sum_eq_single a₀ (fun b _ hne ↦ ite_eq_right_iff.mpr fun h ↦
    absurd (Finset.ext fun s ↦ decide_eq_decide.mp ((h s).symm.trans (ha₀ s))) hne)
    (fun h ↦ absurd (Finset.mem_univ a₀) h)]
  exact ite_eq_left_iff.mpr (fun h ↦ absurd ha₀ h)

lemma ancZ_mul_torusAncSectorProj (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (s : BoundarySite Lx Ly) (a : Finset (BoundarySite Lx Ly)) :
    ancZ s * torusAncSectorProj Lx Ly a =
      (if s ∈ a then (-1 : ℂ) else 1) • torusAncSectorProj Lx Ly a := by
  ext ψ x; simp only [mul_apply_eq_comp, LinearMap.smul_apply, PiLp.smul_apply, smul_eq_mul,
    ancZ_def, pauliZOp_apply, torusAncSectorProj_apply]
  split_ifs with hx hsa
  · simp [(hx s).trans (decide_eq_true hsa)]
  · simp [(hx s).trans (decide_eq_false hsa)]
  all_goals simp

variable {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]

/-- Sector-$a$ twisted Xu–Moore torus Hamiltonian $H_a[g]$ (`eq:D-fusion`). -/
noncomputable def torusTwistedHam (a : Finset (BoundarySite Lx Ly)) (g : ℝ) :
    extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly :=
  ∑ q : TorusSite Lx Ly,
    (((if h : q.1 = 0 ∨ q.2 = 0 then (if ⟨q, h⟩ ∈ a then (-1 : ℂ) else 1) else 1) *
        (g⁻¹ : ℂ)) • extBarePlaquette q + (g : ℂ) • extX q)
lemma torusTwistedHam_def (a : Finset (BoundarySite Lx Ly)) (g : ℝ) :
    torusTwistedHam (Lx := Lx) (Ly := Ly) a g = ∑ q : TorusSite Lx Ly,
      (((if h : q.1 = 0 ∨ q.2 = 0 then (if ⟨q, h⟩ ∈ a then (-1 : ℂ) else 1) else 1) *
          (g⁻¹ : ℂ)) • extBarePlaquette q + (g : ℂ) • extX q) := by rfl

@[simp] lemma torusTwistedHam_empty (g : ℝ) :
    torusTwistedHam (Lx := Lx) (Ly := Ly) ∅ g = -(physLift Lx Ly (xuMooreHam g)) := by
  rw [torusTwistedHam_def, xuMooreHam_def, map_neg, neg_neg, map_sum]
  refine Finset.sum_congr rfl fun q _ ↦ by
    rw [map_add, map_smul, map_smul, physLift_barePlaquette, physLift_physX]; simp

lemma torusTwistedHam_comm_torusAncSectorProj (a b : Finset (BoundarySite Lx Ly)) (g : ℝ) :
    Commute (torusTwistedHam (Lx := Lx) (Ly := Ly) a g) (torusAncSectorProj Lx Ly b) := by
  rw [torusTwistedHam_def]; refine Commute.sum_left Finset.univ _ _ fun q _ ↦ ?_
  have hanc : ∀ {A : extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly},
      (∀ s : BoundarySite Lx Ly, Commute A (ancZ s)) → Commute A (torusAncSectorProj Lx Ly b) :=
    fun h ↦ by rw [torusAncSectorProj_def]; exact Finset.noncommProd_commute _ _ _ _ fun s _ ↦
      ((Commute.one_right _).add_right ((h s).smul_right _)).smul_right _
  exact ((hanc (extBarePlaquette_comm_ancZ q)).smul_left _).add_left
    ((hanc fun s ↦ (ancZ_comm_extBondAlgebra s _ (extX_mem_extBondAlgebra q)).symm).smul_left _)

/-- Block-diagonalization of `extXuMooreHam g` across all twist sectors (`eq:D-fusion`). -/
theorem extXuMooreHam_eq_sum_twistedHam (g : ℝ) :
    extXuMooreHam (Lx := Lx) (Ly := Ly) g =
      ∑ a : Finset (BoundarySite Lx Ly), torusTwistedHam a g * torusAncSectorProj Lx Ly a := by
  conv_lhs => rw [← mul_one (extXuMooreHam (Lx := Lx) (Ly := Ly) g), ← sum_torusAncSectorProj Lx Ly]
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [extXuMooreHam_def, torusTwistedHam_def, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ ↦ ?_; simp only [add_mul, smul_mul_assoc]; congr 1
  by_cases h : q.1 = 0 ∨ q.2 = 0
  · rw [dite_eq_left h, extPlaquette_of_mem h, mul_assoc, ancZ_mul_torusAncSectorProj,
      mul_smul_comm, smul_smul]; congr 1; ring
  · rw [dite_eq_right h, extPlaquette_of_notMem h, one_mul]

/-- **Finite-Torus $\mathcal{D} \times \mathcal{D}$ Fusion Rule** (`eq:D-fusion`). -/
theorem conjStarAlgAut_star_uStartTorus_defectHam_eq_sum (g : ℝ) :
    Unitary.conjStarAlgAut ℂ (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly) (star uStartTorus)
        (Unitary.conjStarAlgAut ℂ (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly) uStartTorus
          (extXuMooreHam g)) =
      ∑ a : Finset (BoundarySite Lx Ly), torusTwistedHam a g * torusAncSectorProj Lx Ly a := by
  rw [conjStarAlgAut_star_conj]; exact extXuMooreHam_eq_sum_twistedHam g

/-- Untwisted physical-sector projection of the torus $\mathcal{D} \times \mathcal{D}$ fusion
rule. -/
theorem projPlus_conj_star_uStartTorus_defectHam (g : ℝ) :
    projPlus Lx Ly *
        (Unitary.conjStarAlgAut ℂ (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly) (star uStartTorus)
          (Unitary.conjStarAlgAut ℂ (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly) uStartTorus
            (extXuMooreHam g))) *
        projPlus Lx Ly =
      -(physLift Lx Ly (xuMooreHam g)) * projPlus Lx Ly := by
  rw [conjStarAlgAut_star_uStartTorus_defectHam_eq_sum, ← extXuMooreHam_eq_sum_twistedHam,
    mul_assoc, extXuMooreHam_mul_projPlus, ← mul_assoc,
    (Commute.neg_right (projPlus_comm_physLift (Lx := Lx) (Ly := Ly) (xuMooreHam g))).eq,
    mul_assoc, ← torusAncSectorProj_empty, torusAncSectorProj_mul_self]

end TorusDxDFusion

end Papers.arxiv_2512_21436
