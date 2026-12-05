module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siye Wu, Haoran Yang, "On a new filtration
   of the variational bicomplex", arXiv:2512.24931, https://arxiv.org/abs/2512.24931. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_24931.Filtration
public import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.FinCases

/-!
# Jet Order One Functional Forms of Arbitrary Vertical Degree

Formalization of Section 5 (second example, $l = 1$, arbitrary $s' = s + 1 \ge 1$) of Siye Wu and
Haoran Yang, *On a new filtration of the variational bicomplex* (`arXiv:2512.24931v1`,
`filt.tex:639–698`): the unlabeled Proposition characterizing $\mathrm{im}(ar{I}_1)$ and
$\ker(ar{I}_1)$ via cyclic sums, specializations $s = 1, 2, 3$, and non-degenerate witnesses.
-/

public section
namespace Papers.arxiv_2512_24931
open Manifold

private theorem units_sq_one (ε : ℤˣ) : (ε : ℤ) * (ε : ℤ) = 1 := by
  rcases Int.units_eq_one_or ε with rfl | rfl <;> rfl

/-! ### 5. Jet order $l = 1$, arbitrary vertical degree $s' = s + 1 \ge 1$ (`filt.tex:644–698`) -/
section PropositionL1

/-- Total antisymmetry of $A^i_{\alpha_1\cdots\alpha_s,\beta}$ in its first $s$ indices. -/
def IsAltFirst {m q s : ℕ} (A : Fin m → (Fin s → Fin q) → Fin q → JetSmoothRing m q) : Prop :=
  ∀ (i : Fin m) (σ : Equiv.Perm (Fin s)) (α : Fin s → Fin q) (β : Fin q),
    A i (α ∘ σ) β = (Equiv.Perm.sign σ : ℤ) • A i α β
theorem isAltFirst_iff {m q s : ℕ} (A : Fin m → (Fin s → Fin q) → Fin q → JetSmoothRing m q) :
    IsAltFirst A ↔ ∀ (i : Fin m) (σ : Equiv.Perm (Fin s)) (α : Fin s → Fin q) (β : Fin q),
      A i (α ∘ σ) β = (Equiv.Perm.sign σ : ℤ) • A i α β := Iff.rfl

private noncomputable def genZero {m q : ℕ} (α : Fin q) : ContactOneForm m q :=
  Finsupp.single ⟨α, 0⟩ 1
private noncomputable def genOne {m q : ℕ} (β : Fin q) (i : Fin m) : ContactOneForm m q :=
  Finsupp.single ⟨β, Pi.single i 1⟩ 1
private noncomputable def wedgeL1Alg {m q : ℕ} (s : ℕ) (α : Fin s → Fin q) (β : Fin q)
    (i : Fin m) : ContactAlgebra m q :=
  (List.ofFn fun k : Fin s ↦ contactForm (m := m) (q := q) (α k) 0).prod *
    contactForm β (Pi.single i 1)
private noncomputable def l1GenSet {m q : ℕ} (s : ℕ) (i : Fin m) (α : Fin s → Fin q)
    (β : Fin q) : Finset (ContactGen m q) :=
  insert ⟨β, Pi.single i 1⟩ (Finset.univ.image fun k : Fin s ↦ ⟨α k, 0⟩)
private def l1GenFun {m q : ℕ} (s : ℕ) (α : Fin s → Fin q) (β : Fin q) (i : Fin m) :
    Fin (s + 1) → ContactGen m q :=
  Fin.snoc (α := fun _ ↦ ContactGen m q) (fun k ↦ ⟨α k, 0⟩) ⟨β, Pi.single i 1⟩

private theorem wedgeL1Alg_eq_ιMulti {m q : ℕ} (s : ℕ) (α : Fin s → Fin q) (β : Fin q)
    (i : Fin m) : wedgeL1Alg (m := m) (q := q) s α β i = ExteriorAlgebra.ιMulti
      (JetSmoothRing m q) (s + 1) (Fin.snoc (fun k ↦ genZero (α k)) (genOne β i)) := by
  let v := fun k ↦ genZero (m := m) (q := q) (α k)
  have hrot : ExteriorAlgebra.ιMulti (JetSmoothRing m q) (s + 1) (Fin.snoc v (genOne β i)) =
      ExteriorAlgebra.ιMulti (JetSmoothRing m q) (s + 1)
        ((Fin.cons (genOne β i) v) ∘ finRotate (s + 1)) := by rw [Fin.snoc_eq_cons_rotate]; rfl
  have h1 : ((-1 : ℤˣ) ^ s) * ((-1 : ℤˣ) ^ s) = 1 := by rw [← pow_add, ← two_mul]; simp
  rw [hrot, AlternatingMap.map_perm, sign_finRotate, Nat.add_sub_cancel,
    ExteriorAlgebra.ιMulti_succ_apply]; simp only [Fin.cons_zero, Matrix.vecTail]
  rw [show (Fin.cons (genOne β i) v ∘ Fin.succ) = v from funext fun _ ↦ rfl,
    ExteriorAlgebra.ι_mul_ιMulti_anticomm, ← mul_smul, h1, one_smul, ExteriorAlgebra.ιMulti_apply]
  simp only [wedgeL1Alg, v, genZero, genOne, contactForm_def]

private theorem wedgeL1Alg_eq_snoc_prod {m q : ℕ} (s : ℕ) (α : Fin s → Fin q) (β : Fin q)
    (i : Fin m) : wedgeL1Alg (m := m) (q := q) s α β i = (List.ofFn fun k : Fin (s + 1) ↦
      contactForm (m := m) (q := q) (l1GenFun s α β i k).fiber (l1GenFun s α β i k).jet).prod := by
  rw [wedgeL1Alg_eq_ιMulti, ExteriorAlgebra.ιMulti_apply]; congr 1
  refine List.ext_getElem (by simp) fun k hk _ ↦ ?_; simp only [List.getElem_ofFn, contactForm_def]
  congr 1; let idx : Fin (s + 1) := ⟨k, by simpa using hk⟩
  change Fin.snoc (α := fun _ ↦ ContactOneForm m q) (fun j ↦ genZero (α j)) (genOne β i) idx =
    Finsupp.single ⟨(l1GenFun s α β i idx).fiber, (l1GenFun s α β i idx).jet⟩ 1
  induction idx using Fin.lastCases <;> simp [l1GenFun, genOne, genZero]

private theorem list_ofFn_eraseIdx {α : Type*} {n : ℕ} (f : Fin (n + 1) → α) (k : Fin (n + 1)) :
    (List.ofFn f).eraseIdx k.val = List.ofFn (k.removeNth f) := by
  refine List.ext_getElem (by simp [List.length_eraseIdx, k.isLt]) fun j hj₁ hj₂ ↦ ?_
  simp only [List.getElem_eraseIdx, List.getElem_ofFn]; split_ifs with hjk <;> refine congrArg f
    (Fin.ext ?_)
  · rw [Fin.succAbove_of_castSucc_lt _ ⟨j, by simpa using hj₂⟩ (Fin.lt_def.mpr hjk)]; rfl
  · rw [Fin.succAbove_of_le_castSucc _ ⟨j, by simpa using hj₂⟩
      (Fin.le_def.mpr (Nat.le_of_not_lt hjk))]; rfl

private theorem ι_mul_removeNth_ιMulti {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {n : ℕ} (u : Fin (n + 1) → M) (p : Fin (n + 1)) :
    ExteriorAlgebra.ι R (u p) * (List.ofFn fun j : Fin n ↦
        ExteriorAlgebra.ι R ((p.removeNth u) j)).prod =
      ((-1 : ℤˣ) ^ p.val : ℤ) • ExteriorAlgebra.ιMulti R (n + 1) u := by
  rw [show (List.ofFn fun j : Fin n ↦ ExteriorAlgebra.ι R ((p.removeNth u) j)).prod =
      ExteriorAlgebra.ιMulti R n (p.removeNth u) from (ExteriorAlgebra.ιMulti_apply _).symm,
    show ExteriorAlgebra.ι R (u p) * ExteriorAlgebra.ιMulti R n (p.removeNth u) =
      ExteriorAlgebra.ιMulti R (n + 1) (Fin.cons (u p) (p.removeNth u)) by
      rw [ExteriorAlgebra.ιMulti_succ_apply, Fin.cons_zero, Matrix.vecTail]; rfl,
    Fin.cons_removeNth_eq_comp_cycleRange_symm, AlternatingMap.map_perm,
    show Equiv.symm p.cycleRange = p.cycleRange⁻¹ from rfl, Equiv.Perm.sign_inv,
    Fin.sign_cycleRange, Units.smul_def, Units.val_pow_eq_pow_val]

private theorem list_prod_contactForm_eq_zero_of_not_inj {m q : ℕ} :
    ∀ {n : ℕ} {g : Fin n → ContactGen m q}, ¬Function.Injective g →
      (List.ofFn fun k : Fin n ↦ contactForm (m := m) (q := q) (g k).fiber (g k).jet).prod = 0 := by
  intro n g hg; rw [show (List.ofFn fun k : Fin n ↦
      contactForm (m := m) (q := q) (g k).fiber (g k).jet).prod =
      ExteriorAlgebra.ιMulti (JetSmoothRing m q) n fun k ↦ Finsupp.single (g k) 1 by
    rw [ExteriorAlgebra.ιMulti_apply]; simp only [contactForm_def]]
  exact ExteriorAlgebra.ιMulti_eq_zero_of_not_inj fun hinj ↦ hg fun a b hab ↦ hinj (by simp [hab])

private theorem list_prod_contactForm_eq_basis_of_inj {m q : ℕ} :
    ∀ (n : ℕ) (g : Fin n → ContactGen m q), Function.Injective g →
      ∃ (ε : ℤˣ) (S : Finset (ContactGen m q)), S.card = n ∧ (∀ a, a ∈ S ↔ ∃ k, g k = a) ∧
        (List.ofFn fun k : Fin n ↦
          contactForm (m := m) (q := q) (g k).fiber (g k).jet).prod = ε • contactAlgBasis m q S
  | 0, _, _ => ⟨1, ∅, rfl, fun _ ↦ by simp, by simp⟩
  | n + 1, g, hg => by
    obtain ⟨ε, S, hcard, hmem, hprod⟩ := list_prod_contactForm_eq_basis_of_inj n (fun k ↦ g k.succ)
      (fun _ _ h ↦ Fin.succ_injective _ (hg h))
    have hnot : g 0 ∉ S := fun h ↦ Fin.succ_ne_zero _ (hg ((hmem _).mp h).choose_spec)
    refine ⟨ε * TauCeti.ExteriorAlgebra.basisEraseSign (g 0) (insert (g 0) S), insert (g 0) S,
      by rw [Finset.card_insert_of_notMem hnot, hcard], fun a ↦ ?_, ?_⟩
    · simp only [Finset.mem_insert, hmem]
      exact ⟨fun h ↦ h.elim (fun ha ↦ ⟨0, ha.symm⟩) fun ⟨k, hk⟩ ↦ ⟨k.succ, hk⟩,
        fun ⟨k, hk⟩ ↦ Fin.cases (fun h ↦ Or.inl h.symm) (fun j hj ↦ Or.inr ⟨j, hj⟩) k hk⟩
    · rw [List.ofFn_succ, List.prod_cons, hprod, mul_smul_comm, contactForm_mul_basis,
        ite_eq_right_iff.mpr fun h ↦ absurd h hnot, mul_smul]

private theorem wedgeL1Alg_eq_zero_of_not_inj {m q s : ℕ} {α : Fin s → Fin q}
    (hα : ¬Function.Injective α) (β : Fin q) (i : Fin m) :
    wedgeL1Alg (m := m) (q := q) s α β i = 0 :=
  (wedgeL1Alg_eq_snoc_prod s α β i).trans <| list_prod_contactForm_eq_zero_of_not_inj fun hinj ↦
    hα fun j₁ j₂ hj ↦ Fin.castSucc_inj.mp (hinj (show l1GenFun s α β i j₁.castSucc =
      l1GenFun s α β i j₂.castSucc by simp [l1GenFun, hj]))

private theorem wedgeL1Alg_eq_basis_of_inj {m q s : ℕ} {α : Fin s → Fin q}
    (hα : Function.Injective α) (β : Fin q) (i : Fin m) :
    ∃ ε : ℤˣ, wedgeL1Alg (m := m) (q := q) s α β i =
      ε • contactAlgBasis m q (l1GenSet s i α β) := by
  have hginj : Function.Injective (l1GenFun s α β i) := fun a b hab ↦ by
    induction a using Fin.lastCases <;> induction b using Fin.lastCases
    · rfl
    · exact absurd (congrArg ContactGen.order hab) (by simp [l1GenFun])
    · exact absurd (congrArg ContactGen.order hab) (by simp [l1GenFun])
    · simp only [l1GenFun, Fin.snoc_castSucc, ContactGen.mk.injEq] at hab
      exact congrArg Fin.castSucc (hα hab.1)
  obtain ⟨ε, S, _, hmem, hprod⟩ :=
    list_prod_contactForm_eq_basis_of_inj (s + 1) (l1GenFun s α β i) hginj
  have hS : S = l1GenSet s i α β := by
    ext a; rw [hmem, l1GenSet, Finset.mem_insert, Finset.mem_image]
    exact ⟨fun ⟨k, hk⟩ ↦ Fin.lastCases (fun h ↦ Or.inl (by simpa [l1GenFun] using h.symm))
      (fun j h ↦ Or.inr ⟨j, Finset.mem_univ _, by simpa [l1GenFun] using h⟩) k hk,
      fun h ↦ h.elim (fun ha ↦ ⟨Fin.last s, by simp [l1GenFun, ha]⟩)
        fun ⟨j, _, hj⟩ ↦ ⟨j.castSucc, by simp [l1GenFun, hj]⟩⟩
  exact ⟨ε, (wedgeL1Alg_eq_snoc_prod s α β i).trans (hS ▸ hprod)⟩

private noncomputable def wedgeL1Form {m q : ℕ} (s : ℕ) (α : Fin s → Fin q) (β : Fin q)
    (i : Fin m) : TopVertForm m q (s + 1) :=
  ⟨wedgeL1Alg s α β i, wedgeL1Alg_eq_ιMulti s α β i ▸
    ExteriorAlgebra.ιMulti_range (JetSmoothRing m q) (s + 1) ⟨_, rfl⟩⟩

private theorem wedgeL1Form_mem_homog {m q : ℕ} (s : ℕ) (α : Fin s → Fin q) (β : Fin q)
    (i : Fin m) : wedgeL1Form (m := m) (q := q) s α β i ∈ homogTopVertForm m q (s + 1) 1 := by
  rw [mem_homogTopVertForm]; intro S hS
  change (contactAlgBasis m q).repr (wedgeL1Alg s α β i) S ≠ 0 at hS
  by_cases hα : Function.Injective α
  · obtain ⟨ε, hε⟩ := wedgeL1Alg_eq_basis_of_inj hα β i
    rw [hε, map_zsmul_unit, Units.smul_def, Module.Basis.repr_self] at hS
    obtain rfl : S = l1GenSet s i α β := by by_contra hne; exact hS (by simp [hne])
    have hnot : (⟨β, Pi.single i 1⟩ : ContactGen m q) ∉
        Finset.univ.image fun k : Fin s ↦ ⟨α k, 0⟩ := fun h ↦ by
      rcases Finset.mem_image.mp h with ⟨k, _, hk⟩
      exact absurd (congrArg ContactGen.order hk) (by simp)
    rw [l1GenSet, jetOrderSet_def, Finset.sum_insert hnot,
      Finset.sum_image fun _ _ _ _ h ↦ hα (congrArg ContactGen.fiber h)]; simp
  · rw [wedgeL1Alg_eq_zero_of_not_inj hα, map_zero, Finsupp.zero_apply] at hS; exact absurd rfl hS

/-- Graded representative $\eta_A = \sum_{i,\alpha,\beta} A^i_{\alpha,\beta}
\theta^{\alpha_0}\wedge\cdots\wedge\theta^{\alpha_{s-1}}\wedge\theta^\beta_{e_i}$
(`filt.tex:646–647`). -/
noncomputable def formL1 (m q s : ℕ) (A : Fin m → (Fin s → Fin q) → Fin q → JetSmoothRing m q) :
    filtTopVertForm m q (s + 1) 1 :=
  ⟨∑ i : Fin m, ∑ α : Fin s → Fin q, ∑ β : Fin q, A i α β • wedgeL1Form s α β i,
    Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun α _ ↦ Submodule.sum_mem _ fun β _ ↦
      Submodule.smul_mem _ _ <| mem_filtTopVertForm.mpr fun S hS ↦
        (mem_homogTopVertForm.mp (wedgeL1Form_mem_homog s α β i) S hS).le⟩
theorem coe_formL1 (m q s : ℕ) (A : Fin m → (Fin s → Fin q) → Fin q → JetSmoothRing m q) :
    ((formL1 m q s A).1 : ContactAlgebra m q) = ∑ i : Fin m, ∑ α : Fin s → Fin q, ∑ β : Fin q,
      A i α β • ((List.ofFn fun k : Fin s ↦ contactForm (m := m) (q := q) (α k) 0).prod *
        contactForm β (Pi.single i 1)) := by simp [formL1, wedgeL1Form, wedgeL1Alg]
private theorem formL1_sub (m q s : ℕ) (A B : Fin m → (Fin s → Fin q) → Fin q → JetSmoothRing m q) :
    formL1 m q s A - formL1 m q s B = formL1 m q s (fun i α β ↦ A i α β - B i α β) := by
  ext1; ext1; simp only [Submodule.coe_sub, coe_formL1, ← Finset.sum_sub_distrib, sub_smul]
private theorem formL1_congr {m q s : ℕ}
    {A B : Fin m → (Fin s → Fin q) → Fin q → JetSmoothRing m q}
    (h : ∀ i α β, A i α β = B i α β) : formL1 m q s A = formL1 m q s B := by
  ext1; ext1; simp only [coe_formL1]; exact Finset.sum_congr rfl fun i _ ↦
    Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ by rw [h i α β]
private theorem formL1_eq_zero_of {m q s : ℕ}
    {A : Fin m → (Fin s → Fin q) → Fin q → JetSmoothRing m q}
    (h : ∀ i α β, A i α β = 0) : formL1 m q s A = 0 := by
  rw [formL1_congr (B := 0) h]; ext1; ext1; simp [coe_formL1]
private theorem formL1_mem_homog (m q s : ℕ)
    (A : Fin m → (Fin s → Fin q) → Fin q → JetSmoothRing m q) :
    (formL1 m q s A).1 ∈ homogTopVertForm m q (s + 1) 1 := by
  dsimp only [formL1]; exact Submodule.sum_mem _ fun _ _ ↦ Submodule.sum_mem _ fun _ _ ↦
    Submodule.sum_mem _ fun _ _ ↦ Submodule.smul_mem _ _ (wedgeL1Form_mem_homog _ _ _ _)
private theorem grTopVertFormEquivHomog_mk_formL1 (m q s : ℕ)
    (A : Fin m → (Fin s → Fin q) → Fin q → JetSmoothRing m q) :
    (grTopVertFormEquivHomog m q (s + 1) 1 (Submodule.Quotient.mk (formL1 m q s A)) :
        TopVertForm m q (s + 1)) = (formL1 m q s A).1 :=
  (grTopVertFormEquivHomog_mk m q (s + 1) 1 _).trans <| projSupport_eq_self_of_mem <|
    mem_topVertFormBySupport.mpr fun S hS ↦ mem_homogTopVertForm.mp (formL1_mem_homog m q s A) S hS

private noncomputable def lastEquiv (s : ℕ) : Fin s ≃ {x : Fin (s + 1) // x ≠ Fin.last s} where
  toFun j := ⟨j.castSucc, Fin.castSucc_ne_last j⟩
  invFun x := Fin.castPred x.1 x.2
  left_inv _ := Fin.castPred_castSucc
  right_inv x := Subtype.ext (Fin.castSucc_castPred x.1 x.2)
private theorem permCastSucc_snoc {X : Type*} {s : ℕ} (σ : Equiv.Perm (Fin s))
    (α : Fin s → X) (β : X) :
    Fin.snoc (α := fun _ ↦ X) (α ∘ σ) β =
      Fin.snoc (α := fun _ ↦ X) α β ∘ (σ.extendDomain (lastEquiv s)) ∧
      Equiv.Perm.sign (σ.extendDomain (lastEquiv s)) = Equiv.Perm.sign σ := by
  refine ⟨funext (Fin.lastCases (by simp [Equiv.Perm.extendDomain_apply_not_subtype]) fun j ↦ ?_),
    Equiv.Perm.sign_extendDomain σ (lastEquiv s)⟩
  have himg := Equiv.Perm.extendDomain_apply_image σ (lastEquiv s) j
  simp only [Fin.snoc_castSucc, Function.comp_apply]
  rw [show (lastEquiv s j : Fin (s + 1)) = j.castSucc from rfl] at himg
  rw [himg]; simp [lastEquiv]
private theorem wedgeL1Alg_comp_perm {m q s : ℕ} (σ : Equiv.Perm (Fin s))
    (α : Fin s → Fin q) (β : Fin q) (i : Fin m) :
    wedgeL1Alg (m := m) (q := q) s (α ∘ σ) β i = (Equiv.Perm.sign σ : ℤ) • wedgeL1Alg s α β i := by
  obtain ⟨hsnoc, hsign⟩ :=
    permCastSucc_snoc σ (fun k ↦ genZero (m := m) (q := q) (α k)) (genOne β i)
  rw [wedgeL1Alg_eq_ιMulti, wedgeL1Alg_eq_ιMulti,
    show (fun k ↦ genZero (m := m) (q := q) ((α ∘ σ) k)) = (fun k ↦ genZero (α k)) ∘ σ from rfl,
    hsnoc, AlternatingMap.map_perm, hsign, Units.smul_def]
private theorem l1GenSet_comp_perm {m q s : ℕ} (i : Fin m) (σ : Equiv.Perm (Fin s))
    (α : Fin s → Fin q) (β : Fin q) :
    l1GenSet (m := m) (q := q) s i (α ∘ σ) β = l1GenSet s i α β := by
  ext g; simp only [l1GenSet, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun h ↦ h.elim Or.inl fun ⟨k, hk⟩ ↦ Or.inr ⟨σ k, hk⟩,
    fun h ↦ h.elim Or.inl fun ⟨k, hk⟩ ↦ Or.inr ⟨σ.symm k, by simpa using hk⟩⟩

private theorem l1GenSet_eq_iff {m q s : ℕ} {i₁ i₂ : Fin m} {α₁ α₂ : Fin s → Fin q}
    {β₁ β₂ : Fin q} (hα₁ : Function.Injective α₁) :
    l1GenSet (m := m) (q := q) s i₁ α₁ β₁ = l1GenSet s i₂ α₂ β₂ ↔
      i₁ = i₂ ∧ β₁ = β₂ ∧ ∃ σ : Equiv.Perm (Fin s), α₁ = α₂ ∘ σ := by
  refine ⟨fun hset ↦ ?_, by rintro ⟨rfl, rfl, σ, rfl⟩; exact l1GenSet_comp_perm i₁ σ α₂ β₁⟩
  have hmem : (⟨β₁, Pi.single i₁ 1⟩ : ContactGen m q) ∈ l1GenSet s i₂ α₂ β₂ :=
    hset ▸ Finset.mem_insert_self _ _
  rcases Finset.mem_insert.mp hmem with h1 | h1
  · have hi : i₁ = i₂ := by
      by_contra hne; have := congrFun (congrArg ContactGen.jet h1) i₁
      simp [Pi.single_eq_same, Pi.single_eq_of_ne hne] at this
    have hβ : β₁ = β₂ := congrArg ContactGen.fiber h1; subst hi; subst hβ
    have hnot (α : Fin s → Fin q) : (⟨β₁, Pi.single i₁ 1⟩ : ContactGen m q) ∉
        Finset.univ.image fun k : Fin s ↦ ⟨α k, 0⟩ := fun h ↦ by
      rcases Finset.mem_image.mp h with ⟨k, _, hk⟩
      exact absurd (congrArg ContactGen.order hk) (by simp)
    have hsub : (Finset.univ.image fun k : Fin s ↦ (⟨α₁ k, 0⟩ : ContactGen m q)) =
        Finset.univ.image fun k : Fin s ↦ ⟨α₂ k, 0⟩ := by
      simpa [l1GenSet, Finset.erase_insert (hnot α₁), Finset.erase_insert (hnot α₂)] using
        congrArg (Finset.erase · ⟨β₁, Pi.single i₁ 1⟩) hset
    have hbij : ∀ j : Fin s, ∃ k : Fin s, α₂ k = α₁ j := fun j ↦ by
      rcases Finset.mem_image.mp (hsub ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j))
        with ⟨k, _, hk⟩; exact ⟨k, congrArg ContactGen.fiber hk⟩
    choose f hf using hbij
    exact ⟨rfl, rfl, Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
      ⟨fun j₁ j₂ hj ↦ hα₁ ((hf j₁).symm.trans (hj ▸ hf j₂)), rfl⟩), funext fun j ↦ (hf j).symm⟩
  · rcases Finset.mem_image.mp h1 with ⟨k, _, hk⟩
    exact absurd (congrArg ContactGen.order hk) (by simp)

private theorem repr_formL1_of_isAltFirst {m q s : ℕ}
    {A : Fin m → (Fin s → Fin q) → Fin q → JetSmoothRing m q} (hA : IsAltFirst A)
    {i₀ : Fin m} {α₀ : Fin s → Fin q} {β₀ : Fin q} (hα₀ : Function.Injective α₀) :
    (contactAlgBasis m q).repr ((formL1 m q s A).1 : ContactAlgebra m q) (l1GenSet s i₀ α₀ β₀) =
      ((Nat.factorial s : ℕ) : ℝ) • (A i₀ α₀ β₀ *
        (contactAlgBasis m q).repr (wedgeL1Alg (m := m) (q := q) s α₀ β₀ i₀)
          (l1GenSet s i₀ α₀ β₀)) := by
  classical
  rw [coe_formL1, map_sum]; simp only [Finsupp.coe_finsetSum, Finset.sum_apply, map_sum,
    show ∀ i α β, (List.ofFn fun k : Fin s ↦ contactForm (m := m) (q := q) (α k) 0).prod *
      contactForm β (Pi.single i 1) = wedgeL1Alg s α β i from fun _ _ _ ↦ rfl]
  have hterm (i : Fin m) (α : Fin s → Fin q) (β : Fin q) :
      (contactAlgBasis m q).repr (A i α β • wedgeL1Alg s α β i) (l1GenSet s i₀ α₀ β₀) =
        if i = i₀ ∧ β = β₀ ∧ ∃ σ : Equiv.Perm (Fin s), α = α₀ ∘ σ then
          A i₀ α₀ β₀ * (contactAlgBasis m q).repr (wedgeL1Alg s α₀ β₀ i₀) (l1GenSet s i₀ α₀ β₀)
        else 0 := by
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul]; by_cases hα : Function.Injective α
    · obtain ⟨ε', hε'⟩ := wedgeL1Alg_eq_basis_of_inj hα β i
      by_cases hset : l1GenSet (m := m) (q := q) s i α β = l1GenSet s i₀ α₀ β₀
      · obtain ⟨rfl, rfl, σ, rfl⟩ := (l1GenSet_eq_iff hα).mp hset
        rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨rfl, rfl, σ, rfl⟩ h, hA i σ α₀ β,
          wedgeL1Alg_comp_perm, map_zsmul, Finsupp.smul_apply, smul_mul_assoc, mul_smul_comm,
          smul_smul, units_sq_one (Equiv.Perm.sign σ), one_smul]
      · rw [hε', map_zsmul_unit, Units.smul_def, Module.Basis.repr_self, Finsupp.smul_apply,
          Finsupp.single_eq_of_ne (Ne.symm hset), smul_zero, mul_zero,
          ite_eq_right_iff.mpr fun h ↦ absurd ((l1GenSet_eq_iff hα).mpr h) hset]
    · rw [wedgeL1Alg_eq_zero_of_not_inj hα, map_zero, Finsupp.zero_apply, mul_zero,
        ite_eq_right_iff.mpr fun ⟨_, _, σ, hσ⟩ ↦ absurd (hσ ▸ hα₀.comp σ.injective) hα]
  simp_rw [hterm]
  rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero
      fun _ _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.1 hi) fun h ↦ absurd (Finset.mem_univ i₀) h]
  refine (Finset.sum_congr rfl fun α _ ↦ Finset.sum_eq_single β₀
    (fun β _ hβ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.2.1 hβ)
    fun h ↦ absurd (Finset.mem_univ β₀) h).trans ?_
  simp only [true_and, ← Finset.sum_filter]
  have himg : Finset.univ.filter (fun α : Fin s → Fin q ↦ ∃ σ : Equiv.Perm (Fin s), α = α₀ ∘ σ) =
      Finset.univ.image (fun σ : Equiv.Perm (Fin s) ↦ α₀ ∘ σ) := by ext α; simp [eq_comm]
  rw [himg, Finset.sum_const, Finset.card_image_of_injective Finset.univ
      (f := fun σ : Equiv.Perm (Fin s) ↦ α₀ ∘ σ) fun _ _ h ↦ Equiv.Perm.ext fun j ↦
        hα₀ (congrFun h j),
    Finset.card_univ, Fintype.card_perm, Fintype.card_fin, Nat.cast_smul_eq_nsmul]

private theorem l1GenSet_of_mem_homog {m q s : ℕ} {η : TopVertForm m q (s + 1)}
    (hη : η ∈ homogTopVertForm m q (s + 1) 1) {S : Finset (ContactGen m q)}
    (hS : (contactAlgBasis m q).repr (η : ContactAlgebra m q) S ≠ 0) :
    ∃ (i₀ : Fin m) (α₀ : Fin s → Fin q) (β₀ : Fin q),
      Function.Injective α₀ ∧ S = l1GenSet s i₀ α₀ β₀ := by
  classical
  have hcard : S.card = s + 1 := by
    by_contra hn; exact hS ((mem_exteriorPower_iff_repr_eq_zero _).mp η.2 S hn)
  have hsum_ord : S.sum ContactGen.order = 1 :=
    jetOrderSet_def S ▸ (mem_homogTopVertForm.mp hη) S hS
  obtain ⟨g₁, hg₁S, hg₁ord⟩ : ∃ g ∈ S, g.order = 1 := by
    by_contra hnone; push Not at hnone
    have h0 : ∀ g ∈ S, g.order = 0 := fun g hg ↦ by
      have := hsum_ord ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hg
      have := hnone g hg; omega
    exact zero_ne_one ((Finset.sum_eq_zero h0).symm.trans hsum_ord)
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin m, g₁.jet = Pi.single i₀ 1 := by
    have hg1o : g₁.order = MultiIndex.degree g₁.jet := ContactGen.order_mk _ _
    have hdeg : MultiIndex.degree g₁.jet = 1 := by omega
    rw [MultiIndex.degree_def] at hdeg
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin m, g₁.jet i₀ ≠ 0 := by
      by_contra h0; push Not at h0
      exact absurd ((Finset.sum_eq_zero fun i _ ↦ h0 i).symm.trans hdeg) Nat.zero_ne_one
    have h1 : g₁.jet i₀ = 1 := by
      have := hdeg ▸ Finset.single_le_sum (f := g₁.jet)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀); omega
    have h0 (j : Fin m) (hj : j ≠ i₀) : g₁.jet j = 0 := by
      have := hdeg ▸ Finset.add_le_sum (f := g₁.jet) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ i₀) (Finset.mem_univ j) hj.symm; omega
    exact ⟨i₀, funext fun j ↦ by by_cases hj : j = i₀ <;> simp [hj, h1, h0]⟩
  let β₀ := g₁.fiber; have hg₁_eq : g₁ = ⟨β₀, Pi.single i₀ 1⟩ := ContactGen.ext rfl hi₀
  let S₀ := S.erase g₁
  have hS₀_card : S₀.card = s := by rw [Finset.card_erase_of_mem hg₁S, hcard]; simp
  have hS₀_zero : ∀ g ∈ S₀, g.jet = 0 := fun g hg ↦ by
    have := hsum_ord ▸ Finset.add_le_sum (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_erase.mp hg).2 hg₁S (Finset.mem_erase.mp hg).1
    have hgo : g.order = MultiIndex.degree g.jet := ContactGen.order_mk _ _
    exact MultiIndex.degree_eq_zero_iff.mp (by omega)
  let eS₀ : Fin s ≃ S₀ := (S₀.equivFinOfCardEq hS₀_card).symm
  let α₀ : Fin s → Fin q := fun k ↦ (eS₀ k).1.fiber
  refine ⟨i₀, α₀, β₀, fun a b hab ↦ eS₀.injective <| Subtype.ext <|
    ContactGen.ext hab ((hS₀_zero _ (eS₀ a).2).trans (hS₀_zero _ (eS₀ b).2).symm), ?_⟩
  ext g; rw [l1GenSet, Finset.mem_insert, Finset.mem_image]
  exact ⟨fun hg ↦ if hgg₁ : g = g₁ then Or.inl (hgg₁.trans hg₁_eq) else
      Or.inr ⟨eS₀.symm ⟨g, Finset.mem_erase.mpr ⟨hgg₁, hg⟩⟩, Finset.mem_univ _,
        ContactGen.ext (by simp [α₀]) (hS₀_zero g (Finset.mem_erase.mpr ⟨hgg₁, hg⟩)).symm⟩,
    fun h ↦ h.elim (fun h ↦ h ▸ hg₁_eq ▸ hg₁S) fun ⟨k, _, hk⟩ ↦ by
      have hk' := (eS₀ k).2
      have hge : (⟨α₀ k, 0⟩ : ContactGen m q) = (eS₀ k).1 :=
        ContactGen.ext rfl (hS₀_zero _ hk').symm
      rw [← hk, hge]; exact (Finset.mem_erase.mp hk').2⟩

private theorem exists_formL1_eq {m q s : ℕ} (x : GrTopVertForm m q (s + 1) 1) :
    ∃ A : Fin m → (Fin s → Fin q) → Fin q → JetSmoothRing m q,
      IsAltFirst A ∧ x = Submodule.Quotient.mk (formL1 m q s A) := by
  classical
  let η := grTopVertFormEquivHomog m q (s + 1) 1 x
  let r := (contactAlgBasis m q).repr (η.1 : ContactAlgebra m q)
  let A : Fin m → (Fin s → Fin q) → Fin q → JetSmoothRing m q := fun i α β ↦
    ((1 : ℝ) / (Nat.factorial s : ℝ)) • ((contactAlgBasis m q).repr
      (wedgeL1Alg (m := m) (q := q) s α β i) (l1GenSet s i α β) * r (l1GenSet s i α β))
  have hA : IsAltFirst A := fun i σ α β ↦ by
    simp only [A, wedgeL1Alg_comp_perm, l1GenSet_comp_perm, map_zsmul, Finsupp.smul_apply,
      smul_mul_assoc, smul_comm ((1 : ℝ) / (Nat.factorial s : ℝ)) (Equiv.Perm.sign σ : ℤ)]
  refine ⟨A, hA, (grTopVertFormEquivHomog m q (s + 1) 1).injective ?_⟩; ext1; ext1
  rw [grTopVertFormEquivHomog_mk_formL1]; apply (contactAlgBasis m q).repr.injective; ext S
  by_cases hS : ∃ (i₀ : Fin m) (α₀ : Fin s → Fin q) (β₀ : Fin q),
      Function.Injective α₀ ∧ S = l1GenSet s i₀ α₀ β₀
  · obtain ⟨i₀, α₀, β₀, hα₀, rfl⟩ := hS; obtain ⟨ε, hε⟩ := wedgeL1Alg_eq_basis_of_inj hα₀ β₀ i₀
    rw [repr_formL1_of_isAltFirst hA hα₀]
    have hrep : (contactAlgBasis m q).repr (wedgeL1Alg (m := m) (q := q) s α₀ β₀ i₀)
        (l1GenSet s i₀ α₀ β₀) = (ε : ℤ) • (1 : JetSmoothRing m q) := by
      rw [hε, map_zsmul_unit, Units.smul_def, Module.Basis.repr_self, Finsupp.smul_apply,
        Finsupp.single_eq_same]
    dsimp only [A]; rw [hrep, smul_mul_assoc, smul_smul, mul_one_div_cancel (Nat.cast_ne_zero.mpr
      (Nat.factorial_ne_zero s)), one_smul, mul_assoc, mul_comm (r (l1GenSet s i₀ α₀ β₀)),
      ← mul_assoc, smul_mul_assoc, mul_smul_comm, ← mul_smul, units_sq_one ε, one_smul, one_mul,
      one_mul]
  · exact (by_contra fun hnz ↦ hS (l1GenSet_of_mem_homog η.2 hnz) : r S = 0).trans
      (by_contra fun hnz ↦ hS (l1GenSet_of_mem_homog (formL1_mem_homog m q s A) hnz) :
        (contactAlgBasis m q).repr ((formL1 m q s A).1 : ContactAlgebra m q) S = 0).symm

private theorem formL1_mk_eq_zero_iff {m q s : ℕ}
    {A : Fin m → (Fin s → Fin q) → Fin q → JetSmoothRing m q} (hA : IsAltFirst A) :
    (Submodule.Quotient.mk (formL1 m q s A) : GrTopVertForm m q (s + 1) 1) = 0 ↔
      ∀ i α β, A i α β = 0 := by
  have heq : formL1 m q s A = 0 ↔ ∀ i α β, A i α β = 0 := by
    refine ⟨fun h i α β ↦ ?_, fun h ↦ formL1_eq_zero_of h⟩
    by_cases hα : Function.Injective α
    · obtain ⟨ε, hε⟩ := wedgeL1Alg_eq_basis_of_inj hα β i
      have hr := congrArg (fun ω : ContactAlgebra m q ↦
          (contactAlgBasis m q).repr ω (l1GenSet s i α β))
        (show ((formL1 m q s A).1 : ContactAlgebra m q) = 0 from by rw [h]; rfl)
      rw [map_zero, Finsupp.zero_apply, repr_formL1_of_isAltFirst hA hα, hε, map_zsmul_unit,
        Units.smul_def, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same,
        mul_smul_comm, mul_one] at hr
      have hr1 := congrArg (fun x ↦ (ε : ℤ) • (((1 : ℝ) / (Nat.factorial s : ℝ)) • x)) hr
      rw [smul_smul, one_div_mul_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s)), one_smul,
        ← mul_smul, units_sq_one ε, one_smul, smul_zero, smul_zero] at hr1
      exact hr1
    · obtain ⟨j₁, j₂, hj, hne⟩ : ∃ j₁ j₂ : Fin s, α j₁ = α j₂ ∧ j₁ ≠ j₂ := by
        by_contra hnone; push Not at hnone; exact hα fun a b hab ↦ hnone a b hab
      have hcomp : α = α ∘ Equiv.swap j₁ j₂ := funext fun k ↦ by
        by_cases h1 : k = j₁
        · subst h1; simp [hj]
        · by_cases h2 : k = j₂ <;> simp [h2, hj, Equiv.swap_apply_of_ne_of_ne h1]
      have heq' : A i α β = -A i α β := by
        calc A i α β = A i (α ∘ Equiv.swap j₁ j₂) β := congrArg (A i · β) hcomp
          _ = (Equiv.Perm.sign (Equiv.swap j₁ j₂) : ℤ) • A i α β := hA i _ α β
          _ = -A i α β := by simp [Equiv.Perm.sign_swap hne]
      have h2 : (2 : ℝ) • A i α β = 0 := by
        rw [two_smul]; conv_lhs => { rhs; rw [heq'] }; exact add_neg_cancel _
      simpa [smul_smul] using congrArg (((1 : ℝ) / 2) • ·) h2
  rw [← (grTopVertFormEquivHomog m q (s + 1) 1).map_eq_zero_iff]
  conv_lhs => rw [Subtype.ext_iff, ZeroMemClass.coe_zero, grTopVertFormEquivHomog_mk_formL1]
  conv_rhs => rw [← heq, Subtype.ext_iff, ZeroMemClass.coe_zero]

/-- Cyclic left shift of $( \alpha_0, \dots, \alpha_{s-1}, \beta )$ by `k` positions. -/
def cyclicShiftL1 {q : ℕ} (s : ℕ) (k : Fin (s + 1)) (α : Fin s → Fin q) (β : Fin q) :
    (Fin s → Fin q) × Fin q :=
  let v : Fin (s + 1) → Fin q := Fin.snoc α β ∘ finCycle k
  (Fin.init v, v (Fin.last s))
private theorem cyclicShiftL1_zero {q : ℕ} (s : ℕ) (α : Fin s → Fin q) (β : Fin q) :
    cyclicShiftL1 s 0 α β = (α, β) :=
  Prod.ext (funext fun _ ↦ by rw [cyclicShiftL1, Fin.init_def]; simp [finCycle_apply])
    (by simp [cyclicShiftL1, finCycle_apply])
private theorem cyclicShiftL1_add {q : ℕ} (s : ℕ) (k₁ k₂ : Fin (s + 1))
    (α : Fin s → Fin q) (β : Fin q) :
    cyclicShiftL1 s k₁ (cyclicShiftL1 s k₂ α β).1 (cyclicShiftL1 s k₂ α β).2 =
      cyclicShiftL1 s (k₂ + k₁) α β := by
  have hsnoc : (Fin.snoc (α := fun _ ↦ Fin q)
        (cyclicShiftL1 s k₁ (cyclicShiftL1 s k₂ α β).1 (cyclicShiftL1 s k₂ α β).2).1
        (cyclicShiftL1 s k₁ (cyclicShiftL1 s k₂ α β).1 (cyclicShiftL1 s k₂ α β).2).2) =
      Fin.snoc (cyclicShiftL1 s (k₂ + k₁) α β).1 (cyclicShiftL1 s (k₂ + k₁) α β).2 := by
    dsimp only [cyclicShiftL1]; rw [Fin.snoc_init_self, Fin.snoc_init_self, Fin.snoc_init_self]
    ext j; simp [finCycle_apply, add_comm k₁ k₂, add_assoc]
  exact Prod.ext (funext fun j ↦ by simpa using congrFun hsnoc j.castSucc)
    (by simpa using congrFun hsnoc (Fin.last s))
private noncomputable def cyclicShiftEquiv {q : ℕ} (s : ℕ) (k : Fin (s + 1)) :
    ((Fin s → Fin q) × Fin q) ≃ ((Fin s → Fin q) × Fin q) where
  toFun p := cyclicShiftL1 s k p.1 p.2
  invFun p := cyclicShiftL1 s (-k) p.1 p.2
  left_inv p := by simp [cyclicShiftL1_add, cyclicShiftL1_zero]
  right_inv p := by simp [cyclicShiftL1_add, cyclicShiftL1_zero]

/-- Signed cyclic coefficient sum appearing in `im(Ī_1)` and `ker(Ī_1)` (`filt.tex:652–655`). -/
noncomputable def cyclicSumCoeff (m q s : ℕ)
    (A : Fin m → (Fin s → Fin q) → Fin q → JetSmoothRing m q)
    (i : Fin m) (α : Fin s → Fin q) (β : Fin q) : JetSmoothRing m q :=
  ∑ k : Fin (s + 1),
    ((-1 : ℝ) ^ (s * k.val)) • A i (cyclicShiftL1 s k α β).1 (cyclicShiftL1 s k α β).2

private theorem neg_one_pow_mul_add_mod (s : ℕ) (a b : Fin (s + 1)) :
    (-1 : ℝ) ^ (s * a.val) * (-1 : ℝ) ^ (s * b.val) = (-1 : ℝ) ^ (s * (a + b).val) := by
  rw [← pow_add, ← mul_add, Fin.val_add]; by_cases h : a.val + b.val < s + 1
  · rw [Nat.mod_eq_of_lt h]
  · have hlt : a.val + b.val - (s + 1) < s + 1 := by omega
    have h1 : (-1 : ℝ) ^ (s * (s + 1)) = 1 := by
      obtain ⟨t, ht⟩ := Nat.even_mul_succ_self s; rw [ht, ← two_mul, pow_mul]; norm_num
    rw [Nat.mod_eq_sub_mod (not_lt.mp h), Nat.mod_eq_of_lt hlt,
      show s * (a.val + b.val) = s * (a.val + b.val - (s + 1)) + s * (s + 1) from by
        rw [← mul_add, Nat.sub_add_cancel (not_lt.mp h)], pow_add, h1, mul_one]
private theorem neg_one_pow_mul_neg (s : ℕ) (a : Fin (s + 1)) :
    (-1 : ℝ) ^ (s * (-a).val) = (-1 : ℝ) ^ (s * a.val) := by
  have h := neg_one_pow_mul_add_mod s a (-a)
  rw [add_neg_cancel, Fin.val_zero, mul_zero, pow_zero] at h
  have h2 := congrArg ((-1 : ℝ) ^ (s * a.val) * ·) h
  rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, show (-1 : ℝ) ^ 2 = 1 by norm_num,
    one_pow, one_mul, mul_one] at h2
  exact h2
private theorem sign_finCycle {s : ℕ} (k : Fin (s + 1)) :
    Equiv.Perm.sign (finCycle k) = (-1 : ℤˣ) ^ (s * k.val) := by
  rw [show finCycle k = (finRotate (s + 1)) ^ k.val from DFunLike.coe_injective
    (by rw [finCycle_eq_finRotate_iterate, Equiv.Perm.coe_pow]), map_pow, sign_finRotate,
    Nat.add_sub_cancel, ← pow_mul]
private theorem finCycle_succ_last {s : ℕ} (u : Fin s) :
    finCycle u.succ (Fin.last s) = u.castSucc := by
  rw [finCycle_apply]; ext; simp only [Fin.val_add, Fin.val_last, Fin.val_succ, Fin.val_castSucc]
  rw [show s + (u.val + 1) = (s + 1) + u.val by omega, Nat.add_mod_left,
    Nat.mod_eq_of_lt (Nat.lt_succ_of_lt u.isLt)]

private theorem isAltFirst_cyclicSumCoeff {m q s : ℕ}
    {A : Fin m → (Fin s → Fin q) → Fin q → JetSmoothRing m q} (hA : IsAltFirst A) :
    IsAltFirst (cyclicSumCoeff m q s A) := by
  intro i σ α β; let σ' : Equiv.Perm (Fin (s + 1)) := σ.extendDomain (lastEquiv s)
  have hsnoc := (permCastSucc_snoc σ α β).1
  simp only [cyclicSumCoeff, Fin.sum_univ_succ, Fin.val_zero, mul_zero, pow_zero, one_smul,
    cyclicShiftL1_zero, hA i σ α β, smul_add, Finset.smul_sum]; congr 1
  have hterm (r : Fin s) : ((-1 : ℝ) ^ (s * (r.succ).val)) •
        A i (cyclicShiftL1 s r.succ (α ∘ σ) β).1 (cyclicShiftL1 s r.succ (α ∘ σ) β).2 =
      (Equiv.Perm.sign σ : ℤ) • (((-1 : ℝ) ^ (s * ((σ r).succ).val)) •
        A i (cyclicShiftL1 s (σ r).succ α β).1 (cyclicShiftL1 s (σ r).succ α β).2) := by
    let ρ : Equiv.Perm (Fin (s + 1)) := (finCycle (σ r).succ).symm * (σ' * finCycle r.succ)
    have hρ_last : ρ (Fin.last s) = Fin.last s := by
      simp only [ρ, Equiv.Perm.mul_apply, finCycle_succ_last r]
      change (finCycle (σ r).succ).symm (σ' (lastEquiv s r).1) = Fin.last s
      rw [Equiv.Perm.extendDomain_apply_image σ (lastEquiv s) r, Equiv.symm_apply_eq]
      exact (finCycle_succ_last (σ r)).symm
    have hρ_iff (x : Fin (s + 1)) : ρ x ≠ Fin.last s ↔ x ≠ Fin.last s :=
      ⟨fun h hxl ↦ h (hxl ▸ hρ_last), fun h hxl ↦ h (ρ.injective (hxl.trans hρ_last.symm))⟩
    let ρ₀ : Equiv.Perm (Fin s) := Equiv.permCongr (lastEquiv s).symm (ρ.subtypePerm hρ_iff)
    have hρ₀_sign : Equiv.Perm.sign ρ₀ = Equiv.Perm.sign ρ := by
      rw [Equiv.Perm.sign_eq_sign_of_equiv ρ₀ (ρ.subtypePerm hρ_iff) (lastEquiv s) fun j ↦ by
        simp [ρ₀, Equiv.permCongr_apply]]
      exact @Equiv.Perm.sign_subtypePerm (Fin (s + 1)) _ _ ρ (fun x ↦ x ≠ Fin.last s) _
        hρ_iff (fun x hx hxl ↦ hx (hxl ▸ hρ_last))
    have h1 : (cyclicShiftL1 s r.succ (α ∘ σ) β).1 = (cyclicShiftL1 s (σ r).succ α β).1 ∘ ρ₀ :=
      funext fun j ↦ by
        simp only [cyclicShiftL1, Fin.init_def, Function.comp_apply]
        rw [hsnoc, show (ρ₀ j).castSucc = ρ j.castSucc by
          simp [ρ₀, lastEquiv, Equiv.permCongr_apply]]
        simp [ρ, σ']
    have h2 : (cyclicShiftL1 s r.succ (α ∘ σ) β).2 = (cyclicShiftL1 s (σ r).succ α β).2 := by
      simp only [cyclicShiftL1, Function.comp_apply, finCycle_succ_last, Fin.snoc_castSucc]
    rw [h1, h2, hA i ρ₀, hρ₀_sign, show Equiv.Perm.sign ρ = (-1 : ℤˣ) ^ (s * ((σ r).succ).val) *
        Equiv.Perm.sign σ * (-1 : ℤˣ) ^ (s * (r.succ).val) by
      simp [ρ, Equiv.Perm.sign_mul, sign_finCycle, Equiv.Perm.sign_extendDomain, σ', mul_assoc]]
    have hreal (ε : ℤˣ) (x : JetSmoothRing m q) : (ε : ℤ) • x = ((ε : ℤ) : ℝ) • x := by
      rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
    rw [hreal, hreal, Units.val_mul, Units.val_mul, Int.cast_mul, Int.cast_mul,
      Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, Int.cast_pow, Int.cast_pow,
      Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, smul_smul, smul_smul]
    congr 1; rw [show (-1 : ℝ) ^ (s * (r.succ).val) * ((-1 : ℝ) ^ (s * ((σ r).succ).val) *
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * (-1 : ℝ) ^ (s * (r.succ).val)) =
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * (-1 : ℝ) ^ (s * ((σ r).succ).val) *
        ((-1 : ℝ) ^ (2 * (s * (r.succ).val))) by ring,
      pow_mul (-1 : ℝ) 2 _, show (-1 : ℝ) ^ 2 = 1 by norm_num, one_pow, mul_one]
  simp_rw [hterm]; exact Equiv.sum_comp σ fun r ↦ (Equiv.Perm.sign σ : ℤ) •
    (((-1 : ℝ) ^ (s * (r.succ).val)) • A i (cyclicShiftL1 s r.succ α β).1
      (cyclicShiftL1 s r.succ α β).2)

private theorem cyclicSumCoeff_cyclicSumCoeff (m q s : ℕ)
    (A : Fin m → (Fin s → Fin q) → Fin q → JetSmoothRing m q)
    (i : Fin m) (α : Fin s → Fin q) (β : Fin q) :
    cyclicSumCoeff m q s (cyclicSumCoeff m q s A) i α β =
      ((s + 1 : ℕ) : ℝ) • cyclicSumCoeff m q s A i α β := by
  simp only [cyclicSumCoeff]
  have hrow (m' : Fin (s + 1)) : ((-1 : ℝ) ^ (s * m'.val)) • ∑ k : Fin (s + 1),
        ((-1 : ℝ) ^ (s * k.val)) • A i (cyclicShiftL1 s k (cyclicShiftL1 s m' α β).1
          (cyclicShiftL1 s m' α β).2).1 (cyclicShiftL1 s k (cyclicShiftL1 s m' α β).1
          (cyclicShiftL1 s m' α β).2).2 =
      ∑ t : Fin (s + 1), ((-1 : ℝ) ^ (s * t.val)) •
        A i (cyclicShiftL1 s t α β).1 (cyclicShiftL1 s t α β).2 := by
    rw [Finset.smul_sum]; simp_rw [smul_smul, neg_one_pow_mul_add_mod, cyclicShiftL1_add]
    exact Equiv.sum_comp (Equiv.addLeft m') fun t ↦ ((-1 : ℝ) ^ (s * t.val)) •
      A i (cyclicShiftL1 s t α β).1 (cyclicShiftL1 s t α β).2
  simp_rw [hrow, Finset.sum_const, Finset.card_fin, Nat.cast_smul_eq_nsmul]

private theorem shiftDeriv_list_prod_contactForm_zero {m q : ℕ} (i : Fin m) :
    ∀ (n : ℕ) (α : Fin n → Fin q),
      shiftDeriv i (List.ofFn fun k : Fin n ↦ contactForm (m := m) (q := q) (α k) 0).prod =
        ∑ r : Fin n, (List.ofFn fun k : Fin n ↦
          if k = r then contactForm (m := m) (q := q) (α k) (Pi.single i 1)
          else contactForm (m := m) (q := q) (α k) 0).prod
  | 0, _ => by simp [shiftDeriv_one]
  | n + 1, α => by
    rw [List.ofFn_succ, List.prod_cons, shiftDeriv_mul, shiftDeriv_contactForm, zero_add,
      shiftDeriv_list_prod_contactForm_zero i n (fun k ↦ α k.succ), Finset.mul_sum,
      Fin.sum_univ_succ]
    refine congrArg₂ (· + ·) (by simp only [Fin.succ_ne_zero, ↓reduceIte, List.ofFn_succ,
      List.prod_cons]) (Finset.sum_congr rfl fun r _ ↦ by
        simp only [Fin.succ_inj, List.ofFn_succ, List.prod_cons,
          ite_eq_right_iff.mpr fun h ↦ absurd h (Fin.succ_ne_zero r).symm])

private theorem gradedInteriorEulerAlg_wedgeL1Alg_tail_rot {m q : ℕ} (s' : ℕ)
    (α : Fin (s' + 1) → Fin q) (β : Fin q) (i : Fin m) (r : Fin (s' + 1)) :
    contactForm (m := m) (q := q) β 0 * (List.ofFn fun p : Fin (s' + 1) ↦
        if p = r then contactForm (α p) (Pi.single i 1) else contactForm (α p) 0).prod =
      ((-1 : ℝ) ^ (s' + 1) * (-1 : ℝ) ^ ((s' + 1) * (r.val + 1))) •
        wedgeL1Alg (s' + 1) (cyclicShiftL1 (s' + 1) r.succ α β).1
          (cyclicShiftL1 (s' + 1) r.succ α β).2 i := by
  let f'' : Fin (s' + 1) → ContactOneForm m q := fun p ↦
    if p = r then genOne (α r) i else genZero (α p)
  let ur : Fin (s' + 2) → ContactOneForm m q := Fin.cons (genZero β) f''
  have hlhs : contactForm (m := m) (q := q) β 0 * (List.ofFn fun p : Fin (s' + 1) ↦
      if p = r then contactForm (α p) (Pi.single i 1) else contactForm (α p) 0).prod =
      ExteriorAlgebra.ιMulti (JetSmoothRing m q) (s' + 2) ur := by
    rw [ExteriorAlgebra.ιMulti_succ_apply, show Matrix.vecTail ur = f'' from funext fun _ ↦ rfl,
      ExteriorAlgebra.ιMulti_apply]; congr 1
    · simp [ur, genZero, contactForm_def]
    · congr 1; refine List.ext_getElem (by simp) fun p _ _ ↦ ?_
      simp only [List.getElem_ofFn]; dsimp only [f'']; split_ifs with hpr
      · rw [hpr]; simp [genOne, contactForm_def]
      · simp [genZero, contactForm_def]
  let w : Fin (s' + 2) → ContactOneForm m q := Fin.snoc
    (fun j ↦ genZero ((cyclicShiftL1 (s' + 1) r.succ α β).1 j))
    (genOne (cyclicShiftL1 (s' + 1) r.succ α β).2 i)
  have hrhs : w = ur ∘ (finRotate (s' + 2) * finCycle r.succ) := by
    have hsnoc_rot : Fin.snoc f'' (genZero (m := m) (q := q) β) = ur ∘ finRotate (s' + 2) :=
      Fin.snoc_eq_cons_rotate f'' _
    change _ = (ur ∘ finRotate (s' + 2)) ∘ finCycle r.succ; rw [← hsnoc_rot]
    refine funext fun k ↦ ?_; induction k using Fin.lastCases with
    | last => simp [w, cyclicShiftL1, finCycle_succ_last r, f'', genOne]
    | cast j =>
      have hne : finCycle r.succ j.castSucc ≠ r.castSucc := fun h ↦ Fin.castSucc_ne_last j
        ((finCycle r.succ).injective (h.trans (finCycle_succ_last r).symm))
      simp only [w, Fin.snoc_castSucc, Function.comp_apply, cyclicShiftL1, Fin.init_def]
      cases hfc : finCycle r.succ j.castSucc using Fin.lastCases with
      | last => simp [Fin.snoc_last]
      | cast p => simp [f'', show p ≠ r from fun h ↦ hne (hfc.trans (by simp [h]))]
  have hrot : ExteriorAlgebra.ιMulti (JetSmoothRing m q) (s' + 2) w =
      ((-1 : ℝ) ^ (s' + 1) * (-1 : ℝ) ^ ((s' + 1) * (r.val + 1))) •
        ExteriorAlgebra.ιMulti (JetSmoothRing m q) (s' + 2) ur := by
    rw [hrhs, AlternatingMap.map_perm, Equiv.Perm.sign_mul, sign_finRotate,
      show s' + 2 - 1 = s' + 1 from rfl, sign_finCycle, Units.smul_def,
      ← Int.cast_smul_eq_zsmul ℝ]; push_cast; rfl
  rw [hlhs, wedgeL1Alg_eq_ιMulti, hrot, smul_smul, show ((-1 : ℝ) ^ (s' + 1) *
      (-1 : ℝ) ^ ((s' + 1) * (r.val + 1))) * ((-1 : ℝ) ^ (s' + 1) *
      (-1 : ℝ) ^ ((s' + 1) * (r.val + 1))) = 1 by
    rw [show ∀ x y : ℝ, (x * y) * (x * y) = x ^ 2 * y ^ 2 from fun _ _ ↦ by ring,
      ← pow_mul, ← pow_mul, mul_comm _ 2, mul_comm _ 2, pow_mul, pow_mul]; norm_num, one_smul]

private theorem gradedInteriorEulerAlg_wedgeL1Alg_head_term {m q : ℕ} (s' : ℕ)
    (α : Fin (s' + 1) → Fin q) (β : Fin q) (i : Fin m) (r : Fin s') :
    let α' : Fin (s' + 1) → Fin q := Fin.snoc (fun j : Fin s' ↦ α j.succ) β
    let I' : Fin (s' + 1) → MultiIndex m := Fin.snoc (fun _ ↦ 0) (Pi.single i 1)
    ((-1 : ℝ) ^ (r.castSucc.val + 1)) • (contactForm (α' r.castSucc) 0 *
        signedIteratedShiftDeriv (I' r.castSucc) (contactForm (α 0) 0 * ((List.ofFn fun
          j : Fin (s' + 1) ↦ contactForm (m := m) (q := q) (α' j) (I' j)).eraseIdx
            r.castSucc.val).prod)) =
      wedgeL1Alg (m := m) (q := q) (s' + 1) α β i := by
  intro α' I'
  let u : Fin (s' + 2) → ContactOneForm m q := Fin.snoc (fun k ↦ genZero (α k)) (genOne β i)
  have hu_succ (k : Fin (s' + 1)) : contactForm (m := m) (q := q) (α' k) (I' k) =
      ExteriorAlgebra.ι (JetSmoothRing m q) (u k.succ) := by
    induction k using Fin.lastCases with
    | last => simp [α', I', u, genOne, contactForm_def]
    | cast j =>
      simp only [u, show j.castSucc.succ = j.succ.castSucc from rfl, Fin.snoc_castSucc]
      simp [α', I', genZero, contactForm_def]
  rw [show α' r.castSucc = α r.succ by simp [α'], show I' r.castSucc = 0 by simp [I'],
    signedIteratedShiftDeriv_zero, list_ofFn_eraseIdx]
  have hperm : contactForm (m := m) (q := q) (α r.succ) 0 * (contactForm (α 0) 0 *
        (List.ofFn (r.castSucc.removeNth fun j ↦ contactForm (α' j) (I' j))).prod) =
      ExteriorAlgebra.ι (JetSmoothRing m q) (u r.castSucc.succ) *
        (List.ofFn fun j : Fin (s' + 1) ↦
          ExteriorAlgebra.ι (JetSmoothRing m q) ((r.castSucc.succ.removeNth u) j)).prod := by
    have h0 : contactForm (m := m) (q := q) (α 0) 0 =
        ExteriorAlgebra.ι (JetSmoothRing m q) (u 0) := by simp [u, genZero, contactForm_def]
    have h1 : contactForm (m := m) (q := q) (α r.succ) 0 =
        ExteriorAlgebra.ι (JetSmoothRing m q) (u r.castSucc.succ) := by
      simp only [u, show r.castSucc.succ = r.succ.castSucc from rfl, Fin.snoc_castSucc]
      simp [genZero, contactForm_def]
    rw [h1, h0]; congr 1; rw [List.ofFn_succ, List.prod_cons]; congr 1
    exact congrArg List.prod <| congrArg List.ofFn <| funext fun j ↦ by
      simp only [Fin.removeNth, hu_succ, Fin.succ_succAbove_succ]
  rw [hperm, ι_mul_removeNth_ιMulti u r.castSucc.succ, Fin.val_succ, Fin.val_castSucc,
    ← wedgeL1Alg_eq_ιMulti, ← Int.cast_smul_eq_zsmul ℝ]
  push_cast; rw [smul_smul, ← pow_add, ← two_mul, pow_mul]; norm_num

private theorem gradedInteriorEulerAlg_wedgeL1Alg {m q s : ℕ} (f : JetSmoothRing m q)
    (α : Fin s → Fin q) (β : Fin q) (i : Fin m) :
    gradedInteriorEulerAlg m q (s + 1) (f • wedgeL1Alg s α β i) =
      f • (wedgeL1Alg s α β i - ((1 : ℝ) / ((s + 1 : ℕ) : ℝ)) • ∑ k : Fin (s + 1),
        ((-1 : ℝ) ^ (s * k.val)) •
          wedgeL1Alg s (cyclicShiftL1 s k α β).1 (cyclicShiftL1 s k α β).2 i) := by
  cases s with
  | zero =>
    rw [show wedgeL1Alg (m := m) (q := q) 0 α β i = contactAlgBasis m q {⟨β, Pi.single i 1⟩} by
        rw [wedgeL1Alg, List.ofFn_zero, List.prod_nil, one_mul, contactAlgBasis_singleton],
      map_smul, gradedInteriorEulerAlg_basis, Finset.sum_singleton, contactContract_basis,
      ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_singleton_self _) h), Finset.erase_singleton,
      Units.smul_def, map_zsmul, contactAlgBasis_empty, signedIteratedShiftDeriv_single,
      shiftDeriv_one, neg_zero, smul_zero, mul_zero, smul_zero, smul_zero]
    simp [wedgeL1Alg, List.ofFn_zero, List.prod_nil, one_mul, cyclicShiftL1_zero]
  | succ s' =>
    let α' : Fin (s' + 1) → Fin q := Fin.snoc (fun j : Fin s' ↦ α j.succ) β
    let I' : Fin (s' + 1) → MultiIndex m := Fin.snoc (fun _ ↦ 0) (Pi.single i 1)
    have hw : wedgeL1Alg (m := m) (q := q) (s' + 1) α β i = contactForm (α 0) 0 *
        (List.ofFn fun k : Fin (s' + 1) ↦ contactForm (α' k) (I' k)).prod := by
      have hlist : (List.ofFn fun k : Fin (s' + 1) ↦ contactForm (m := m) (q := q) (α' k) (I' k)) =
          (List.ofFn fun j : Fin s' ↦ contactForm (α j.succ) 0) ++
            [contactForm β (Pi.single i 1)] := List.ext_getElem (by simp) fun k hk _ ↦ by
        have hk1 : k < s' + 1 := by simpa using hk
        simp only [List.getElem_ofFn]; by_cases hlt : k < s'
        · rw [List.getElem_append_left (by simpa using hlt), List.getElem_ofFn]
          have hc : (⟨k, hk1⟩ : Fin (s' + 1)) = (⟨k, hlt⟩ : Fin s').castSucc := rfl
          rw [hc]; dsimp only [α', I']; rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
        · have hks : k = s' := by omega
          have hl : (⟨k, hk1⟩ : Fin (s' + 1)) = Fin.last s' := Fin.ext hks
          rw [List.getElem_append_right (by simp [hks]), hl]
          simp only [List.length_ofFn, hks, Nat.sub_self, List.getElem_singleton]
          dsimp only [α', I']; rw [Fin.snoc_last, Fin.snoc_last]
      rw [wedgeL1Alg, List.ofFn_succ, List.prod_cons, mul_assoc, hlist, List.prod_append,
        List.prod_singleton]
    rw [hw, gradedInteriorEulerAlg_mul_prod, ← hw, smul_comm ((1 : ℝ) / ((s' + 1 + 1 : ℕ) : ℝ)) f]
    congr 1; rw [Fin.sum_univ_castSucc]
    have hhead : (∑ r : Fin s', ((-1 : ℝ) ^ (r.castSucc.val + 1)) •
          (contactForm (α' r.castSucc) 0 * signedIteratedShiftDeriv (I' r.castSucc)
            (contactForm (α 0) 0 * ((List.ofFn fun j : Fin (s' + 1) ↦
              contactForm (α' j) (I' j)).eraseIdx r.castSucc.val).prod))) =
        (s' : ℝ) • wedgeL1Alg (m := m) (q := q) (s' + 1) α β i := by
      rw [Finset.sum_congr rfl fun r _ ↦ gradedInteriorEulerAlg_wedgeL1Alg_head_term s' α β i r,
        Finset.sum_const, Finset.card_fin, Nat.cast_smul_eq_nsmul]
    have htail : ((-1 : ℝ) ^ ((Fin.last s').val + 1)) •
          (contactForm (α' (Fin.last s')) 0 * signedIteratedShiftDeriv (I' (Fin.last s'))
            (contactForm (α 0) 0 * ((List.ofFn fun j : Fin (s' + 1) ↦
              contactForm (α' j) (I' j)).eraseIdx (Fin.last s').val).prod)) =
        -(∑ r : Fin (s' + 1), ((-1 : ℝ) ^ ((s' + 1) * (r.val + 1))) • wedgeL1Alg (m := m) (q := q)
          (s' + 1) (cyclicShiftL1 (s' + 1) r.succ α β).1
          (cyclicShiftL1 (s' + 1) r.succ α β).2 i) := by
      have her : contactForm (α 0) 0 * ((List.ofFn fun j : Fin (s' + 1) ↦
            contactForm (α' j) (I' j)).eraseIdx (Fin.last s').val).prod =
          (List.ofFn fun k : Fin (s' + 1) ↦ contactForm (m := m) (q := q) (α k) 0).prod := by
        rw [list_ofFn_eraseIdx, List.ofFn_succ, List.prod_cons]
        congr 1; congr 1; ext j; simp [Fin.init_def, α', I']
      rw [show α' (Fin.last s') = β by simp [α'], show I' (Fin.last s') =
        Pi.single i 1 by simp [I'], her, Fin.val_last, signedIteratedShiftDeriv_single,
        shiftDeriv_list_prod_contactForm_zero, mul_neg, Finset.mul_sum, smul_neg, Finset.smul_sum]
      congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [gradedInteriorEulerAlg_wedgeL1Alg_tail_rot s' α β i r, smul_smul]; congr 1
      rw [← mul_assoc, ← pow_add, ← pow_add,
        show s' + 1 + (s' + 1) + (s' + 1) * (r.val + 1) =
          (s' + 1) * (r.val + 1) + 2 * (s' + 1) by ring,
        pow_add, pow_mul (-1 : ℝ) 2 (s' + 1), show (-1 : ℝ) ^ 2 = 1 by norm_num, one_pow, mul_one]
    have hsum : ∑ k : Fin (s' + 1 + 1), ((-1 : ℝ) ^ ((s' + 1) * k.val)) • wedgeL1Alg (s' + 1)
          (cyclicShiftL1 (s' + 1) k α β).1 (cyclicShiftL1 (s' + 1) k α β).2 i =
        wedgeL1Alg (s' + 1) α β i + ∑ r : Fin (s' + 1), ((-1 : ℝ) ^ ((s' + 1) * (r.val + 1))) •
          wedgeL1Alg (s' + 1) (cyclicShiftL1 (s' + 1) r.succ α β).1
            (cyclicShiftL1 (s' + 1) r.succ α β).2 i := by
      rw [Fin.sum_univ_succ, Fin.val_zero, mul_zero, pow_zero, one_smul, cyclicShiftL1_zero]; rfl
    rw [hhead, htail]
    have halg : wedgeL1Alg (m := m) (q := q) (s' + 1) α β i +
          ((s' : ℝ) • wedgeL1Alg (s' + 1) α β i + -∑ r : Fin (s' + 1),
            ((-1 : ℝ) ^ ((s' + 1) * (r.val + 1))) • wedgeL1Alg (s' + 1)
              (cyclicShiftL1 (s' + 1) r.succ α β).1 (cyclicShiftL1 (s' + 1) r.succ α β).2 i) =
        ((s' + 1 + 1 : ℕ) : ℝ) • wedgeL1Alg (s' + 1) α β i - ∑ k : Fin (s' + 1 + 1),
          ((-1 : ℝ) ^ ((s' + 1) * k.val)) • wedgeL1Alg (s' + 1)
            (cyclicShiftL1 (s' + 1) k α β).1 (cyclicShiftL1 (s' + 1) k α β).2 i := by
      rw [hsum, Nat.cast_add, Nat.cast_add, Nat.cast_one, add_smul, add_smul, one_smul]; module
    exact (congrArg (((1 : ℝ) / ((s' + 1 + 1 : ℕ) : ℝ)) • ·) halg).trans <| by
      rw [smul_sub, smul_smul,
        one_div_mul_cancel (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (s' + 1))), one_smul]

/-- Explicit action of $\bar{I}_1$ on $\mathrm{Gr}^1 \Omega^{m,s+1}$ (`filt.tex:666–673`). -/
theorem prop_l1_gradedInteriorEuler_apply (m q s : ℕ)
    (A : Fin m → (Fin s → Fin q) → Fin q → JetSmoothRing m q) :
    gradedInteriorEulerAll m q (s + 1) 1 (Submodule.Quotient.mk (formL1 m q s A)) =
      Submodule.Quotient.mk (formL1 m q s (fun i α β ↦
        A i α β - ((1 : ℝ) / ((s + 1 : ℕ) : ℝ)) • cyclicSumCoeff m q s A i α β)) := by
  apply (grTopVertFormEquivHomog m q (s + 1) 1).injective; ext1; ext1
  rw [gradedInteriorEulerAll_eq_gradedInteriorEulerAlg, grTopVertFormEquivHomog_mk_formL1,
    grTopVertFormEquivHomog_mk_formL1, coe_formL1, coe_formL1, map_sum]
  simp_rw [map_sum, show ∀ i α β, (List.ofFn fun k : Fin s ↦
      contactForm (m := m) (q := q) (α k) 0).prod * contactForm β (Pi.single i 1) =
    wedgeL1Alg s α β i from fun _ _ _ ↦ rfl, gradedInteriorEulerAlg_wedgeL1Alg]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp_rw [smul_sub, sub_smul, Finset.sum_sub_distrib]; congr 1
  simp_rw [smul_comm (A i _ _) ((1 : ℝ) / ((s + 1 : ℕ) : ℝ)), Finset.smul_sum]
  conv_lhs => arg 2; ext α; rw [Finset.sum_comm]
  rw [Finset.sum_comm]; simp only [cyclicSumCoeff, Finset.smul_sum, Finset.sum_smul]
  conv_rhs => arg 2; ext α; rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  have hreindex (k : Fin (s + 1)) : (∑ α : Fin s → Fin q, ∑ β : Fin q,
        ((1 : ℝ) / ((s + 1 : ℕ) : ℝ)) • A i α β • ((-1 : ℝ) ^ (s * k.val)) •
          wedgeL1Alg s (cyclicShiftL1 s k α β).1 (cyclicShiftL1 s k α β).2 i) =
      ∑ α : Fin s → Fin q, ∑ β : Fin q,
        (((1 : ℝ) / ((s + 1 : ℕ) : ℝ)) * ((-1 : ℝ) ^ (s * (-k).val))) •
          A i (cyclicShiftL1 s (-k) α β).1 (cyclicShiftL1 s (-k) α β).2 •
          wedgeL1Alg s α β i := by
    rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
    refine (Equiv.sum_comp (cyclicShiftEquiv s (-k)) (fun p ↦ ((1 : ℝ) / ((s + 1 : ℕ) : ℝ)) •
      A i p.1 p.2 • ((-1 : ℝ) ^ (s * k.val)) •
      wedgeL1Alg s (cyclicShiftL1 s k p.1 p.2).1 (cyclicShiftL1 s k p.1 p.2).2 i)).symm.trans ?_
    refine Finset.sum_congr rfl fun ⟨α, β⟩ _ ↦ ?_
    simp only [cyclicShiftEquiv, Equiv.coe_fn_mk, cyclicShiftL1_add, neg_add_cancel,
      cyclicShiftL1_zero, neg_one_pow_mul_neg]; rw [smul_comm (A i _ _), smul_smul]
  simp_rw [hreindex]
  simpa only [Equiv.neg_apply, smul_smul, smul_assoc] using
    Equiv.sum_comp (Equiv.neg _) fun k ↦ ∑ α : Fin s → Fin q, ∑ β : Fin q,
      (((1 : ℝ) / ((s + 1 : ℕ) : ℝ)) * ((-1 : ℝ) ^ (s * k.val))) •
        A i (cyclicShiftL1 s k α β).1 (cyclicShiftL1 s k α β).2 • wedgeL1Alg s α β i

private theorem isAltFirst_cyclicSub {m q s : ℕ}
    {B : Fin m → (Fin s → Fin q) → Fin q → JetSmoothRing m q} (hB : IsAltFirst B) :
    IsAltFirst (fun i α β ↦
      B i α β - ((1 : ℝ) / ((s + 1 : ℕ) : ℝ)) • cyclicSumCoeff m q s B i α β) := fun i σ α β ↦ by
  simp only [smul_sub, hB i σ α β, isAltFirst_cyclicSumCoeff hB i σ α β,
    smul_comm ((1 : ℝ) / ((s + 1 : ℕ) : ℝ)) (Equiv.Perm.sign σ : ℤ)]
private theorem isAltFirst_cyclicSmul {m q s : ℕ}
    {B : Fin m → (Fin s → Fin q) → Fin q → JetSmoothRing m q} (hB : IsAltFirst B) :
    IsAltFirst (fun i α β ↦ ((1 : ℝ) / ((s + 1 : ℕ) : ℝ)) • cyclicSumCoeff m q s B i α β) :=
  fun i σ α β ↦ by simp only [isAltFirst_cyclicSumCoeff hB i σ α β,
    smul_comm ((1 : ℝ) / ((s + 1 : ℕ) : ℝ)) (Equiv.Perm.sign σ : ℤ)]

/-- Image of $\bar{I}_1$ on $\mathrm{Gr}^1 \Omega^{m,s+1}$ (`filt.tex:652–653`). -/
theorem prop_l1_range (m q s : ℕ) :
    ∀ x : GrTopVertForm m q (s + 1) 1,
      x ∈ LinearMap.range (gradedInteriorEulerAll m q (s + 1) 1) ↔
        ∃ A, IsAltFirst A ∧ (∀ i α β, cyclicSumCoeff m q s A i α β = 0) ∧
          x = Submodule.Quotient.mk (formL1 m q s A) := fun x ↦ ⟨fun ⟨y, hy⟩ ↦ by
  subst hy; obtain ⟨B, hB, rfl⟩ := exists_formL1_eq y
  refine ⟨_, isAltFirst_cyclicSub hB, fun i α β ↦ ?_, prop_l1_gradedInteriorEuler_apply m q s B⟩
  have hlin : cyclicSumCoeff m q s (fun i α β ↦ B i α β - ((1 : ℝ) / ((s + 1 : ℕ) : ℝ)) •
      cyclicSumCoeff m q s B i α β) i α β = cyclicSumCoeff m q s B i α β -
      ((1 : ℝ) / ((s + 1 : ℕ) : ℝ)) • cyclicSumCoeff m q s (cyclicSumCoeff m q s B) i α β := by
    simp only [cyclicSumCoeff, smul_sub, Finset.sum_sub_distrib]; rw [Finset.smul_sum]
    exact congrArg _ <| Finset.sum_congr rfl fun k _ ↦ smul_comm ((-1 : ℝ) ^ (s * k.val)) _ _
  rw [hlin, cyclicSumCoeff_cyclicSumCoeff, smul_smul,
    one_div_mul_cancel (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero s)), one_smul, sub_self],
  fun ⟨A, _, hcyc, hx⟩ ↦ ⟨Submodule.Quotient.mk (formL1 m q s A), by
    rw [hx, prop_l1_gradedInteriorEuler_apply]; simp only [hcyc, smul_zero, sub_zero]⟩⟩

/-- Kernel of $\bar{I}_1$ on $\mathrm{Gr}^1 \Omega^{m,s+1}$ (`filt.tex:654–655`). -/
theorem prop_l1_ker (m q s : ℕ) :
    ∀ x : GrTopVertForm m q (s + 1) 1,
      x ∈ LinearMap.ker (gradedInteriorEulerAll m q (s + 1) 1) ↔
        ∃ A, IsAltFirst A ∧
          (∀ i α β, ((s + 1 : ℕ) : ℝ) • A i α β = cyclicSumCoeff m q s A i α β) ∧
          x = Submodule.Quotient.mk (formL1 m q s A) := fun x ↦ ⟨fun hx ↦ by
  rw [LinearMap.mem_ker] at hx; obtain ⟨B, hB, rfl⟩ := exists_formL1_eq x
  let A : Fin m → (Fin s → Fin q) → Fin q → JetSmoothRing m q := fun i α β ↦
    ((1 : ℝ) / ((s + 1 : ℕ) : ℝ)) • cyclicSumCoeff m q s B i α β
  refine ⟨A, isAltFirst_cyclicSmul hB, fun i α β ↦ ?_, ?_⟩
  · have hlin : cyclicSumCoeff m q s A i α β = ((1 : ℝ) / ((s + 1 : ℕ) : ℝ)) •
        cyclicSumCoeff m q s (cyclicSumCoeff m q s B) i α β := by
      simp only [cyclicSumCoeff, A]; rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ smul_comm _ _ _
    have hne : ((s + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero s)
    rw [hlin, cyclicSumCoeff_cyclicSumCoeff, smul_smul, smul_smul, mul_one_div_cancel hne,
      one_div_mul_cancel hne]
  · rw [show Submodule.Quotient.mk (formL1 m q s B) = Submodule.Quotient.mk (formL1 m q s B) -
        gradedInteriorEulerAll m q (s + 1) 1 (Submodule.Quotient.mk (formL1 m q s B)) from by
        rw [hx, sub_zero], prop_l1_gradedInteriorEuler_apply, ← Submodule.Quotient.mk_sub,
          formL1_sub]
    exact congrArg Submodule.Quotient.mk <| formL1_congr fun i α β ↦ by simp [A],
  fun ⟨A, _, hcyc, hx⟩ ↦ by
    rw [hx, LinearMap.mem_ker, prop_l1_gradedInteriorEuler_apply, formL1_eq_zero_of fun i α β ↦ by
      rw [← hcyc i α β, smul_smul, one_div_mul_cancel (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero s)),
        one_smul, sub_self], Submodule.Quotient.mk_zero]⟩

/-- Specialization $s' = 1, l = 1$: $\bar{I}_1 = 0$ on $\mathrm{Gr}^1 \Omega^{m,1}$
(`filt.tex:689`). -/
theorem prop_l1_s1_eq_zero (m q : ℕ) : gradedInteriorEulerAll m q 1 1 = 0 := by
  refine LinearMap.ext fun x ↦ ?_; obtain ⟨A, _, rfl⟩ := exists_formL1_eq (s := 0) x
  rw [prop_l1_gradedInteriorEuler_apply, LinearMap.zero_apply,
    formL1_eq_zero_of fun i α β ↦ by simp [cyclicSumCoeff, cyclicShiftL1_zero],
    Submodule.Quotient.mk_zero]

/-- Specialization $s' = 2, l = 1$: recovers Corollary `cor:s=2` at $l = 1$ (`filt.tex:690`). -/
theorem prop_l1_s2_range_ker (m q : ℕ) :
    (∀ x : GrTopVertForm m q 2 1,
      x ∈ LinearMap.range (gradedInteriorEulerAll m q 2 1) ↔
        ∃ A : Fin m → Fin q → Fin q → JetSmoothRing m q, (∀ i α β, A i α β = A i β α) ∧
          x = Submodule.Quotient.mk (formL1 m q 1 (fun i u β ↦ A i (u 0) β))) ∧
    (∀ x : GrTopVertForm m q 2 1,
      x ∈ LinearMap.ker (gradedInteriorEulerAll m q 2 1) ↔
        ∃ A : Fin m → Fin q → Fin q → JetSmoothRing m q, (∀ i α β, A i α β = -A i β α) ∧
          x = Submodule.Quotient.mk (formL1 m q 1 (fun i u β ↦ A i (u 0) β))) := by
  have hcyc1 (B : Fin m → (Fin 1 → Fin q) → Fin q → JetSmoothRing m q)
      (i : Fin m) (u : Fin 1 → Fin q) (β : Fin q) :
      cyclicSumCoeff m q 1 B i u β = B i u β - B i (fun _ ↦ β) (u 0) := by
    rw [cyclicSumCoeff, Fin.sum_univ_two]
    simp only [Fin.val_zero, mul_zero, pow_zero, one_smul, cyclicShiftL1_zero,
      Fin.val_one, mul_one, pow_one, neg_one_smul, sub_eq_add_neg]
    have h1 : (cyclicShiftL1 1 1 u β).1 = fun _ ↦ β := funext fun k ↦ by
      rw [Subsingleton.elim k 0]; dsimp only [cyclicShiftL1, Fin.init_def, Function.comp_apply]
      rw [finCycle_apply, show (0 : Fin 1).castSucc + 1 = Fin.last 1 from rfl, Fin.snoc_last]
    have h2 : (cyclicShiftL1 1 1 u β).2 = u 0 := by simp [cyclicShiftL1, finCycle_apply]
    rw [h1, h2]
  have halt1 (C : Fin m → Fin q → Fin q → JetSmoothRing m q) :
      IsAltFirst (fun i (u : Fin 1 → Fin q) β ↦ C i (u 0) β) := fun i σ u β ↦ by
    rw [Subsingleton.elim σ 1, Equiv.Perm.sign_one, Units.val_one, one_zsmul]; rfl
  have hre (B : Fin m → (Fin 1 → Fin q) → Fin q → JetSmoothRing m q) :
      formL1 m q 1 B = formL1 m q 1 (fun i u β ↦ B i (fun _ ↦ u 0) β) :=
    formL1_congr fun i u β ↦ congrArg (fun v ↦ B i v β)
      (funext fun k ↦ by rw [Subsingleton.elim k 0])
  refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [prop_l1_range m q 1 x]
    exact ⟨fun ⟨B, _, hB, hx⟩ ↦ ⟨fun i α β ↦ B i (fun _ ↦ α) β,
        fun i α β ↦ sub_eq_zero.mp (hcyc1 B i (fun _ ↦ α) β ▸ hB i (fun _ ↦ α) β),
        hx.trans (congrArg Submodule.Quotient.mk (hre B))⟩,
      fun ⟨A, hA, hx⟩ ↦ ⟨fun i u β ↦ A i (u 0) β, halt1 A,
        fun i u β ↦ (hcyc1 _ i u β).trans (sub_eq_zero.mpr (hA i (u 0) β)), hx⟩⟩
  · rw [prop_l1_ker m q 1 x]
    refine ⟨fun ⟨B, _, hB, hx⟩ ↦ ⟨fun i α β ↦ B i (fun _ ↦ α) β, fun i α β ↦ ?_,
        hx.trans (congrArg Submodule.Quotient.mk (hre B))⟩,
      fun ⟨A, hA, hx⟩ ↦ ⟨fun i u β ↦ A i (u 0) β, halt1 A, fun i u β ↦ ?_, hx⟩⟩
    · have h0 := hB i (fun _ ↦ α) β
      rw [hcyc1, show ((1 + 1 : ℕ) : ℝ) = 2 by norm_num, two_smul ℝ] at h0
      exact eq_neg_iff_add_eq_zero.mpr (by
        have h1 := congrArg (· - B i (fun _ ↦ α) β) h0
        simpa [sub_add_cancel] using congrArg (· + B i (fun _ ↦ β) α) h1)
    · dsimp only; rw [hcyc1, hA i (u 0) β]; norm_num; module

private theorem cyclicSumCoeff_two {m q : ℕ}
    (A : Fin m → (Fin 2 → Fin q) → Fin q → JetSmoothRing m q) (i : Fin m) (α β γ : Fin q) :
    cyclicSumCoeff m q 2 A i ![α, β] γ = A i ![α, β] γ + A i ![β, γ] α + A i ![γ, α] β := by
  have hsn : Fin.snoc (α := fun _ ↦ Fin q) ![α, β] γ = ![α, β, γ] :=
    funext fun k ↦ by fin_cases k <;> rfl
  have h1 : cyclicShiftL1 2 1 ![α, β] γ = (![β, γ], α) := Prod.ext (funext fun k ↦ by
    rw [cyclicShiftL1, Fin.init_def]; dsimp; rw [hsn]; fin_cases k <;> simp [finCycle_apply])
    (by rw [cyclicShiftL1]; dsimp; rw [hsn]; simp [finCycle_apply])
  have h2 : cyclicShiftL1 2 2 ![α, β] γ = (![γ, α], β) := Prod.ext (funext fun k ↦ by
    rw [cyclicShiftL1, Fin.init_def]; dsimp; rw [hsn]; fin_cases k <;> simp [finCycle_apply])
    (by rw [cyclicShiftL1]; dsimp; rw [hsn]; simp [finCycle_apply])
  rw [cyclicSumCoeff, Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, mul_zero, mul_one, mul_two, pow_zero,
    one_smul, cyclicShiftL1_zero, show (-1 : ℝ) ^ 2 = 1 by norm_num,
    show (-1 : ℝ) ^ 4 = 1 by norm_num, h1, h2, add_assoc]

/-- Specialization $s' = 3, l = 1$: explicit cyclic characterization of $\mathrm{im}(\bar{I}_1)$
and $\ker(\bar{I}_1)$ (`filt.tex:691–698`). -/
theorem prop_l1_s3_explicit (m q : ℕ) :
    (∀ x : GrTopVertForm m q 3 1,
      x ∈ LinearMap.range (gradedInteriorEulerAll m q 3 1) ↔
        ∃ A : Fin m → (Fin 2 → Fin q) → Fin q → JetSmoothRing m q, IsAltFirst A ∧
          (∀ i α β γ, A i ![α, β] γ + A i ![β, γ] α + A i ![γ, α] β = 0) ∧
          x = Submodule.Quotient.mk (formL1 m q 2 A)) ∧
    (∀ x : GrTopVertForm m q 3 1,
      x ∈ LinearMap.ker (gradedInteriorEulerAll m q 3 1) ↔
        ∃ A : Fin m → (Fin 2 → Fin q) → Fin q → JetSmoothRing m q, IsAltFirst A ∧
          (∀ i α β γ, (2 : ℝ) • A i ![α, β] γ = A i ![β, γ] α + A i ![γ, α] β) ∧
          x = Submodule.Quotient.mk (formL1 m q 2 A)) := by
  have hu2 (u : Fin 2 → Fin q) : u = ![u 0, u 1] := funext fun k ↦ by fin_cases k <;> rfl
  refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [prop_l1_range m q 2 x]
    exact ⟨fun ⟨A, hA, hc, hx⟩ ↦
        ⟨A, hA, fun i α β γ ↦ by simpa [cyclicSumCoeff_two] using hc i ![α, β] γ, hx⟩,
      fun ⟨A, hA, hc, hx⟩ ↦
        ⟨A, hA, fun i u β ↦ by rw [hu2 u, cyclicSumCoeff_two]; exact hc i (u 0) (u 1) β, hx⟩⟩
  · rw [prop_l1_ker m q 2 x]
    refine ⟨fun ⟨A, hA, hc, hx⟩ ↦ ⟨A, hA, fun i α β γ ↦ ?_, hx⟩,
      fun ⟨A, hA, hc, hx⟩ ↦ ⟨A, hA, fun i u β ↦ ?_, hx⟩⟩
    · have h0 := hc i ![α, β] γ
      rw [cyclicSumCoeff_two, show ((2 + 1 : ℕ) : ℝ) = 3 by norm_num, add_assoc] at h0
      have hsub := congrArg (· - A i ![α, β] γ) h0
      rwa [show (3 : ℝ) • A i ![α, β] γ - A i ![α, β] γ = (2 : ℝ) • A i ![α, β] γ by module,
        add_sub_cancel_left] at hsub
    · rw [hu2 u, cyclicSumCoeff_two, show ((2 + 1 : ℕ) : ℝ) = 3 by norm_num, add_assoc]
      have hadd := congrArg (A i ![u 0, u 1] β + ·) (hc i (u 0) (u 1) β)
      rwa [show A i ![u 0, u 1] β + (2 : ℝ) • A i ![u 0, u 1] β = (3 : ℝ) • A i ![u 0, u 1] β
        by module] at hadd

end PropositionL1

/-! ### 6. Unconditional non-degenerate witnesses -/
section NonDegenerateWitnesses

/-- Explicit nonzero elements in both $\mathrm{im}(\bar{I}_1)$ and $\ker(\bar{I}_1)$ on
$\mathrm{Gr}^1 \Omega^{1,3}$. -/
theorem exists_nonzero_range_and_ker_l1_s3 :
    ∃ x y : GrTopVertForm 1 3 3 1,
      x ≠ 0 ∧ x ∈ LinearMap.range (gradedInteriorEulerAll 1 3 3 1) ∧
      y ≠ 0 ∧ y ∈ LinearMap.ker (gradedInteriorEulerAll 1 3 3 1) := by
  let B : Fin 1 → (Fin 2 → Fin 3) → Fin 3 → JetSmoothRing 1 3 := fun _ α β ↦
    if α 0 = 0 ∧ α 1 = 1 ∧ β = 2 then 1 else if α 0 = 1 ∧ α 1 = 0 ∧ β = 2 then -1 else 0
  have hB : IsAltFirst B := fun _ σ α β ↦ by
    have h01 (x : Fin 2) : x = 0 ∨ x = 1 := by fin_cases x <;> simp
    have hσ : σ = 1 ∨ σ = Equiv.swap 0 1 := (h01 (σ 0)).elim
      (fun h0 ↦ Or.inl <| Equiv.Perm.ext fun k ↦ by
        have h1 : σ 1 = 1 := (h01 (σ 1)).resolve_left fun h ↦
          absurd (σ.injective (h.trans h0.symm)) (by decide)
        fin_cases k <;> simp [h0, h1])
      fun h0 ↦ Or.inr <| Equiv.Perm.ext fun k ↦ by
        have h1 : σ 1 = 0 := (h01 (σ 1)).resolve_right fun h ↦
          absurd (σ.injective (h.trans h0.symm)) (by decide)
        fin_cases k <;> simp [h0, h1]
    rcases hσ with rfl | rfl
    · simp
    · simp only [Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1), Units.val_neg, Units.val_one,
        neg_one_zsmul, B, Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
      split_ifs <;> simp_all
  let A_rng : Fin 1 → (Fin 2 → Fin 3) → Fin 3 → JetSmoothRing 1 3 := fun i α β ↦
    B i α β - ((1 : ℝ) / 3) • cyclicSumCoeff 1 3 2 B i α β
  let A_ker : Fin 1 → (Fin 2 → Fin 3) → Fin 3 → JetSmoothRing 1 3 := fun i α β ↦
    ((1 : ℝ) / 3) • cyclicSumCoeff 1 3 2 B i α β
  let x : GrTopVertForm 1 3 3 1 := Submodule.Quotient.mk (formL1 1 3 2 A_rng)
  let y : GrTopVertForm 1 3 3 1 := Submodule.Quotient.mk (formL1 1 3 2 A_ker)
  have hcyc_eval : cyclicSumCoeff 1 3 2 B 0 ![0, 1] 2 = 1 := by rw [cyclicSumCoeff_two]; simp [B]
  have hx_eq : x = gradedInteriorEulerAll 1 3 3 1 (Submodule.Quotient.mk (formL1 1 3 2 B)) := by
    rw [prop_l1_gradedInteriorEuler_apply]; rfl
  have hy_eq : y = Submodule.Quotient.mk (formL1 1 3 2 B) - x := by
    rw [← Submodule.Quotient.mk_sub, formL1_sub]
    exact congrArg Submodule.Quotient.mk <| formL1_congr fun i α β ↦ by simp [A_ker, A_rng]
  refine ⟨x, y, ?_, ⟨Submodule.Quotient.mk (formL1 1 3 2 B), hx_eq.symm⟩, ?_, ?_⟩
  · intro hx0
    have h0 := (formL1_mk_eq_zero_iff (isAltFirst_cyclicSub hB)).mp hx0 0 ![0, 1] 2
    simp only [hcyc_eval, show B 0 ![0, 1] 2 = 1 by simp [B],
      show ((2 + 1 : ℕ) : ℝ) = 3 by norm_num] at h0
    rw [show (1 : JetSmoothRing 1 3) - ((1 : ℝ) / 3) • 1 = ((2 : ℝ) / 3) • 1 by module] at h0
    exact (one_ne_zero (α := JetSmoothRing 1 3))
      (by simpa [smul_smul] using congrArg (((3 : ℝ) / 2) • ·) h0)
  · intro hy0
    have h0 := (formL1_mk_eq_zero_iff (isAltFirst_cyclicSmul hB)).mp hy0 0 ![0, 1] 2
    simp only [hcyc_eval, show ((2 + 1 : ℕ) : ℝ) = 3 by norm_num] at h0
    exact (one_ne_zero (α := JetSmoothRing 1 3))
      (by simpa [smul_smul] using congrArg ((3 : ℝ) • ·) h0)
  · rw [LinearMap.mem_ker, hy_eq, map_sub, hx_eq, gradedInteriorEulerAll_idem (by omega), sub_self]


end NonDegenerateWitnesses

end Papers.arxiv_2512_24931
