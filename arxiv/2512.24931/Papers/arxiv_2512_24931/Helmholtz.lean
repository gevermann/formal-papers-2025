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
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Functional $2$-Forms and the Helmholtz Conditions

Formalization of Section 5 (first example, $s = 2$) of Siye Wu and Haoran Yang, *On a new
filtration of the variational bicomplex* (`arXiv:2512.24931v1`, `filt.tex:577–637`):
`leDegMultiIndices`, `eqDegMultiIndices`, Corollary `cor:s=2`, the Helmholtz conditions for
arbitrary jet order $l$ (including graded projections $\mu_k$, $\mu_l$ and Case-1 counterexamples
to two intermediate display signs at `filt.tex:613–632`), and variational/non-variational
witnesses.
-/

public section
namespace Papers.arxiv_2512_24931
open Manifold
/-! ### 1. Finite multi-index sets by degree -/
section MultiIndexSets

/-- Finite set of multi-indices in `MultiIndex m` of total degree at most `l`. -/
def leDegMultiIndices (m l : ℕ) : Finset (MultiIndex m) := MultiIndex.degreeLeFinset m l
theorem leDegMultiIndices_def (m l : ℕ) :
    leDegMultiIndices m l = MultiIndex.degreeLeFinset m l := by rfl
@[simp] theorem mem_leDegMultiIndices {m l : ℕ} {I : MultiIndex m} :
    I ∈ leDegMultiIndices m l ↔ MultiIndex.degree I ≤ l := MultiIndex.mem_degreeLeFinset_iff
theorem zero_mem_leDegMultiIndices (m l : ℕ) :
    (0 : MultiIndex m) ∈ leDegMultiIndices m l := mem_leDegMultiIndices.mpr (by simp)

/-- Finite set of multi-indices in `MultiIndex m` of total degree equal to `l`. -/
def eqDegMultiIndices (m l : ℕ) : Finset (MultiIndex m) :=
  (leDegMultiIndices m l).filter (fun I ↦ MultiIndex.degree I = l)
theorem eqDegMultiIndices_def (m l : ℕ) : eqDegMultiIndices m l =
    (leDegMultiIndices m l).filter (fun I ↦ MultiIndex.degree I = l) := by rfl
@[simp] theorem mem_eqDegMultiIndices {m l : ℕ} {I : MultiIndex m} :
    I ∈ eqDegMultiIndices m l ↔ MultiIndex.degree I = l :=
  ⟨fun h ↦ (Finset.mem_filter.mp h).2,
   fun h ↦ Finset.mem_filter.mpr ⟨mem_leDegMultiIndices.mpr h.le, h⟩⟩
@[simp] theorem eqDegMultiIndices_zero (m : ℕ) : eqDegMultiIndices m 0 = {0} := by
  ext I; simp [MultiIndex.degree_eq_zero_iff]

end MultiIndexSets

/-! ### 2. Private algebraic and basis helpers -/
section Helpers

private theorem contactForm_mul_eq_basis_of_lt {m q : ℕ} {g₁ g₂ : ContactGen m q} (hlt : g₁ < g₂) :
    contactForm g₁.fiber g₁.jet * contactForm g₂.fiber g₂.jet = contactAlgBasis m q {g₁, g₂} := by
  rw [contactAlgBasis_def, TauCeti.ExteriorAlgebra.basis_pair (contactOneFormBasis m q) hlt,
    contactOneFormBasis_apply, contactOneFormBasis_apply, ← contactForm_def, ← contactForm_def]

private theorem half_sign_involution {m q : ℕ} (k : ℕ) (x y : JetSmoothRing m q) :
    ((1 : ℝ) / 2) • (x + ((-1 : ℝ) ^ k) • y) =
      ((-1 : ℝ) ^ k) • (((1 : ℝ) / 2) • (y + ((-1 : ℝ) ^ k) • x)) := by
  simp only [smul_add, smul_smul]; rw [show (-1 : ℝ) ^ k * ((1 : ℝ) / 2 * (-1) ^ k) = 1 / 2 by
    rw [mul_left_comm, ← pow_add, ← two_mul, pow_mul]; norm_num,
    mul_comm ((-1 : ℝ) ^ k) ((1 : ℝ) / 2), add_comm]

private theorem units_sq_one (ε : ℤˣ) : (ε : ℤ) * (ε : ℤ) = 1 := by
  rcases Int.units_eq_one_or ε with rfl | rfl <;> rfl

private theorem pair_eq_pair_of_lt {α : Type*} [LinearOrder α] {a₁ b₁ a₂ b₂ : α}
    (h₁ : a₁ < b₁) (h₂ : a₂ < b₂) (h : ({a₁, b₁} : Finset α) = {a₂, b₂}) : a₁ = a₂ ∧ b₁ = b₂ := by
  rcases Finset.mem_insert.mp (h ▸ Finset.mem_insert_self a₁ {b₁}) with rfl | h1 <;>
    have hn := Finset.mem_insert.mp (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b₁))
  · exact ⟨rfl, hn.elim (fun e ↦ absurd h₁ (e ▸ lt_irrefl _)) Finset.mem_singleton.mp⟩
  · rw [Finset.mem_singleton] at h1; subst h1
    exact hn.elim (fun e ↦ absurd (e ▸ h₂) (not_lt_of_gt h₁))
      (fun e ↦ absurd (Finset.mem_singleton.mp e).symm h₁.ne)

private theorem repr_smul_contactForm_mul_pair {m q : ℕ} (f : JetSmoothRing m q)
    (α₁ β₁ : Fin q) (I₁ J₁ : MultiIndex m) {α₂ β₂ : Fin q} {I₂ J₂ : MultiIndex m}
    (hab : (⟨α₂, I₂⟩ : ContactGen m q) < ⟨β₂, J₂⟩) :
    (contactAlgBasis m q).repr (f • (contactForm α₁ I₁ * contactForm β₁ J₁))
        {⟨α₂, I₂⟩, ⟨β₂, J₂⟩} =
      (if (⟨α₁, I₁⟩ : ContactGen m q) = ⟨α₂, I₂⟩ ∧ (⟨β₁, J₁⟩ : ContactGen m q) = ⟨β₂, J₂⟩
          then f else 0) -
        (if (⟨β₁, J₁⟩ : ContactGen m q) = ⟨α₂, I₂⟩ ∧ (⟨α₁, I₁⟩ : ContactGen m q) = ⟨β₂, J₂⟩
            then f else 0) := by
  classical
  let g₁ : ContactGen m q := ⟨α₁, I₁⟩; let g₂ : ContactGen m q := ⟨β₁, J₁⟩
  let a : ContactGen m q := ⟨α₂, I₂⟩; let b : ContactGen m q := ⟨β₂, J₂⟩
  have hlt_eval (x y : ContactGen m q) (hxy : x < y) : (contactAlgBasis m q).repr
      (f • (contactForm x.fiber x.jet * contactForm y.fiber y.jet)) {a, b} =
      if x = a ∧ y = b then f else 0 := by
    rw [contactForm_mul_eq_basis_of_lt hxy, map_smul, Module.Basis.repr_self, Finsupp.smul_single,
      smul_eq_mul, mul_one]
    simp only [Finsupp.single_apply, show ({x, y} : Finset (ContactGen m q)) = {a, b} ↔
      x = a ∧ y = b from ⟨pair_eq_pair_of_lt hxy hab, fun ⟨h1, h2⟩ ↦ by rw [h1, h2]⟩]
  change (contactAlgBasis m q).repr (f • (contactForm g₁.fiber g₁.jet *
    contactForm g₂.fiber g₂.jet)) {a, b} = (if g₁ = a ∧ g₂ = b then f else 0) -
    (if g₂ = a ∧ g₁ = b then f else 0)
  have hab' : a < b := hab; rcases lt_trichotomy g₁ g₂ with hlt | heq | hgt
  · have h2 : ¬(g₂ = a ∧ g₁ = b) := fun ⟨u, v⟩ ↦ lt_asymm hlt (by rw [← u, ← v] at hab'; exact hab')
    simp only [hlt_eval g₁ g₂ hlt, h2, ↓reduceIte, sub_zero]
  · have h1 : ¬(g₁ = a ∧ g₂ = b) := fun ⟨u, v⟩ ↦ hab'.ne (u.symm.trans (heq ▸ v))
    have h2 : ¬(g₂ = a ∧ g₁ = b) := fun ⟨u, v⟩ ↦ hab'.ne (u.symm.trans (heq ▸ v))
    simp only [show contactForm g₁.fiber g₁.jet * contactForm g₂.fiber g₂.jet = 0 from
      heq ▸ contactForm_mul_self _ _, smul_zero, map_zero, Finsupp.zero_apply, h1, h2, ↓reduceIte,
      sub_zero]
  · have h1 : ¬(g₁ = a ∧ g₂ = b) := fun ⟨u, v⟩ ↦ lt_asymm hgt (by rw [← u, ← v] at hab'; exact hab')
    rw [contactForm_mul_comm]; simp only [smul_neg, map_neg, Finsupp.neg_apply,
      hlt_eval g₂ g₁ hgt, h1, ↓reduceIte, zero_sub]

private theorem repr_sum_contactPair_eq {m q : ℕ} (K : Finset (MultiIndex m))
    (C : Fin q → Fin q → MultiIndex m → JetSmoothRing m q) {α₀ β₀ : Fin q} {I₀ : MultiIndex m}
    (hI₀ : I₀ ∈ K) (hlt : (⟨α₀, 0⟩ : ContactGen m q) < ⟨β₀, I₀⟩) :
    (contactAlgBasis m q).repr (∑ α : Fin q, ∑ β : Fin q, ∑ I ∈ K,
        C α β I • (contactForm α 0 * contactForm β I)) {⟨α₀, 0⟩, ⟨β₀, I₀⟩} =
      C α₀ β₀ I₀ - if I₀ = 0 then C β₀ α₀ 0 else 0 := by
  classical
  rw [map_sum]; simp only [Finsupp.coe_finsetSum, Finset.sum_apply, map_sum]
  simp_rw [fun α β I ↦ repr_smul_contactForm_mul_pair (C α β I) α β 0 I hlt, Finset.sum_sub_distrib]
  simp only [ContactGen.ext_iff, and_true]; congr 1
  · simp_rw [ite_and]; simp [Finset.sum_ite_eq', hI₀]
  · by_cases h0 : I₀ = 0
    · subst h0; simp only [↓reduceIte, and_true]; simp_rw [ite_and]; simp [Finset.sum_ite_eq', hI₀]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0]; exact Finset.sum_eq_zero fun _ _ ↦
        Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
          ite_eq_right_iff.mpr fun ⟨_, _, h⟩ ↦ absurd h.symm h0

end Helpers

/-! ### 3. Corollary `cor:s=2`: explicit $\bar{I}_l$ on $\mathrm{Gr}^l \Omega^{m,2}_0$ -/
section CorollaryS2

private noncomputable def contactPairForm {m q : ℕ} (α β : Fin q) (I J : MultiIndex m) :
    TopVertForm m q 2 := ⟨contactForm α I * contactForm β J, by
  rw [contactForm_def]; exact TauCeti.ExteriorAlgebra.ι_mul_mem_exteriorPower _
    (contactForm_mem_exteriorPower_one β J)⟩

/-- Graded representative $\sum_{\alpha,\beta}\sum_{|I|=l} A^I_{\alpha\beta} \theta^\alpha
\wedge \theta^\beta_I \in F^l \Omega^{m,2}_0$ (`filt.tex:583–585`). -/
noncomputable def formS2 (m q l : ℕ) (A : Fin q → Fin q → MultiIndex m → JetSmoothRing m q) :
    filtTopVertFormZero m q 2 l :=
  ⟨∑ α : Fin q, ∑ β : Fin q, ∑ I ∈ eqDegMultiIndices m l, A α β I • contactPairForm α β 0 I,
    Submodule.sum_mem _ fun α _ ↦ Submodule.sum_mem _ fun β _ ↦ Submodule.sum_mem _ fun I hI ↦
      Submodule.smul_mem _ _ <| by
        rw [filtTopVertFormZero_eq_span]; refine Submodule.subset_span ⟨![α, β], ![0, I], ⟨0, rfl⟩,
          ?_, ?_⟩ <;> simp [Fin.sum_univ_two, mem_eqDegMultiIndices.mp hI, List.ofFn_succ,
            List.ofFn_zero, mul_one, contactPairForm]⟩
theorem coe_formS2 (m q l : ℕ) (A : Fin q → Fin q → MultiIndex m → JetSmoothRing m q) :
    ((formS2 m q l A).1 : ContactAlgebra m q) = ∑ α : Fin q, ∑ β : Fin q,
      ∑ I ∈ eqDegMultiIndices m l, A α β I • (contactForm α 0 * contactForm β I) := by
  simp [formS2, contactPairForm]
private theorem formS2_mem_homog (m q l : ℕ)
    (A : Fin q → Fin q → MultiIndex m → JetSmoothRing m q) :
    (formS2 m q l A).1 ∈ homogTopVertForm m q 2 l := by
  dsimp only [formS2]; refine Submodule.sum_mem _ fun α _ ↦ Submodule.sum_mem _ fun β _ ↦
    Submodule.sum_mem _ fun I hI ↦ Submodule.smul_mem _ _ <| mem_homogTopVertForm.mpr fun S hS ↦ ?_
  change (contactAlgBasis m q).repr (contactForm α 0 * contactForm β I) S ≠ 0 at hS
  rcases lt_trichotomy (⟨α, 0⟩ : ContactGen m q) ⟨β, I⟩ with hlt | heq | hgt
  · rw [contactForm_mul_eq_basis_of_lt hlt, Module.Basis.repr_self] at hS
    obtain rfl : S = {⟨α, 0⟩, ⟨β, I⟩} := by by_contra h; exact hS (by simp [h])
    rw [jetOrderSet_def, Finset.sum_pair hlt.ne]; simp [mem_eqDegMultiIndices.mp hI]
  · cases heq; simp [contactForm_mul_self] at hS
  · rw [contactForm_mul_comm, contactForm_mul_eq_basis_of_lt hgt, map_neg,
      Module.Basis.repr_self, Finsupp.neg_apply] at hS
    obtain rfl : S = {⟨β, I⟩, ⟨α, 0⟩} := by by_contra h; exact hS (by simp [h])
    rw [jetOrderSet_def, Finset.sum_pair hgt.ne]; simp [mem_eqDegMultiIndices.mp hI]
private theorem formS2_sub (m q l : ℕ) (A B : Fin q → Fin q → MultiIndex m → JetSmoothRing m q) :
    formS2 m q l A - formS2 m q l B = formS2 m q l (fun α β I ↦ A α β I - B α β I) := by
  ext1; ext1; simp only [Submodule.coe_sub, coe_formS2, ← Finset.sum_sub_distrib, sub_smul]
private theorem formS2_congr {m q l : ℕ} {A B : Fin q → Fin q → MultiIndex m → JetSmoothRing m q}
    (h : ∀ α β I, MultiIndex.degree I = l → A α β I = B α β I) :
    formS2 m q l A = formS2 m q l B := by
  ext1; ext1; simp only [coe_formS2]; exact Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl
    fun β _ ↦ Finset.sum_congr rfl fun I hI ↦ by rw [h α β I (mem_eqDegMultiIndices.mp hI)]
private theorem formS2_eq_zero_of {m q l : ℕ}
    {A : Fin q → Fin q → MultiIndex m → JetSmoothRing m q}
    (h : ∀ α β I, MultiIndex.degree I = l → A α β I = 0) : formS2 m q l A = 0 := by
  rw [formS2_congr (B := 0) h]; ext1; ext1; simp [coe_formS2]
private theorem grTopVertFormZeroEquivHomog_mk_formS2 (m q l : ℕ)
    (A : Fin q → Fin q → MultiIndex m → JetSmoothRing m q) :
    (grTopVertFormZeroEquivHomog m q 2 l (Submodule.Quotient.mk (formS2 m q l A)) :
        TopVertForm m q 2) = (formS2 m q l A).1 :=
  (grTopVertFormZeroEquivHomog_mk m q 2 l _).trans <| projSupport_eq_self_of_mem <|
    mem_topVertFormBySupport.mpr fun S hS ↦ mem_homogTopVertForm.mp (formS2_mem_homog m q l A) S hS

private theorem pair_zero_order_of_homog {m q l : ℕ} {η : TopVertForm m q 2}
    (h0 : η ∈ topVertFormZero m q 2) (hl : η ∈ homogTopVertForm m q 2 l)
    {S : Finset (ContactGen m q)} (hS : (contactAlgBasis m q).repr (η : ContactAlgebra m q) S ≠ 0) :
    ∃ (α β : Fin q) (I : MultiIndex m), I ∈ eqDegMultiIndices m l ∧
      (⟨α, 0⟩ : ContactGen m q) < ⟨β, I⟩ ∧ S = {⟨α, 0⟩, ⟨β, I⟩} := by
  have hcard : S.card = 2 := by
    by_contra hn; exact hS ((mem_exteriorPower_iff_repr_eq_zero _).mp η.2 S hn)
  rcases Finset.card_eq_two.mp hcard with ⟨a, b, hab, rfl⟩
  obtain ⟨g₁, g₂, hlt, hS_eq⟩ :
      ∃ g₁ g₂ : ContactGen m q, g₁ < g₂ ∧ ({a, b} : Finset _) = {g₁, g₂} :=
    (lt_trichotomy a b).elim (fun h ↦ ⟨a, b, h, rfl⟩)
      fun h ↦ h.elim (fun e ↦ absurd e hab) fun h ↦ ⟨b, a, h, Finset.pair_comm a b⟩
  have hg1_zero : g₁.jet = 0 := by
    rcases (hasZeroOrderGen_iff _).mp (mem_topVertFormZero.mp h0 {a, b} hS) with ⟨g, hgS, hg0⟩
    rw [hS_eq] at hgS; rcases Finset.mem_insert.mp hgS with rfl | hg2; · exact hg0
    · have hg20 : g₂.jet = 0 := (Finset.mem_singleton.mp hg2) ▸ hg0
      have hle : g₁.order ≤ g₂.order :=
        not_lt.mp fun hgt ↦ absurd (ContactGen.lt_of_order_lt hgt) (lt_asymm hlt)
      have hg1o : g₁.order = MultiIndex.degree g₁.jet := ContactGen.order_mk _ _
      have hg2o : g₂.order = 0 := by rw [ContactGen.order_mk, hg20]; simp
      exact MultiIndex.degree_eq_zero_iff.mp (by omega)
  have hord := mem_homogTopVertForm.mp hl {a, b} hS
  rw [hS_eq, jetOrderSet_def, Finset.sum_pair hlt.ne] at hord
  have hg1o : g₁.order = 0 := by rw [ContactGen.order_mk, hg1_zero]; simp
  have hg2o : g₂.order = MultiIndex.degree g₂.jet := ContactGen.order_mk _ _
  have hg1_mk : (⟨g₁.fiber, 0⟩ : ContactGen m q) = g₁ := ContactGen.ext rfl hg1_zero.symm
  exact ⟨g₁.fiber, g₂.fiber, g₂.jet, mem_eqDegMultiIndices.mpr (by omega),
    by simpa [hg1_mk] using hlt, hg1_mk ▸ hS_eq⟩

private theorem exists_formS2_eq {m q l : ℕ} (x : GrTopVertFormZero m q 2 l) :
    ∃ A : Fin q → Fin q → MultiIndex m → JetSmoothRing m q,
      x = Submodule.Quotient.mk (formS2 m q l A) := by
  classical
  let η := grTopVertFormZeroEquivHomog m q 2 l x
  let r := (contactAlgBasis m q).repr (η.1 : ContactAlgebra m q)
  let A : Fin q → Fin q → MultiIndex m → JetSmoothRing m q := fun α β I ↦
    if (⟨α, 0⟩ : ContactGen m q) < ⟨β, I⟩ then r {⟨α, 0⟩, ⟨β, I⟩} else 0
  refine ⟨A, (grTopVertFormZeroEquivHomog m q 2 l).injective ?_⟩; ext1; ext1
  rw [grTopVertFormZeroEquivHomog_mk_formS2]; apply (contactAlgBasis m q).repr.injective; ext S
  by_cases hS : ∃ (α β : Fin q) (I : MultiIndex m),
      I ∈ eqDegMultiIndices m l ∧ (⟨α, 0⟩ : ContactGen m q) < ⟨β, I⟩ ∧ S = {⟨α, 0⟩, ⟨β, I⟩}
  · obtain ⟨α, β, I, hI, hlt, rfl⟩ := hS
    rw [coe_formS2, repr_sum_contactPair_eq (eqDegMultiIndices m l) A hI hlt,
      show A α β I = r {⟨α, 0⟩, ⟨β, I⟩} from ite_eq_left_iff.mpr fun h ↦ absurd hlt h,
      show (if I = 0 then A β α 0 else 0) = 0 from by
        split_ifs with h0; · subst h0; exact ite_eq_right_iff.mpr fun h ↦ absurd h (lt_asymm hlt)
        · rfl, sub_zero]
  · exact (by_contra fun hnz ↦ hS (pair_zero_order_of_homog (mem_homogTopVertFormZero.mp η.2).1
      (mem_homogTopVertFormZero.mp η.2).2 hnz) : r S = 0).trans
      (by_contra fun hnz ↦ hS (pair_zero_order_of_homog (mem_filtTopVertFormZero.mp
        (formS2 m q l A).2).1 (formS2_mem_homog m q l A) hnz) :
        (contactAlgBasis m q).repr ((formS2 m q l A).1 : ContactAlgebra m q) S = 0).symm

/-- Explicit action of $\bar{I}_l$ on $\mathrm{Gr}^l \Omega^{m,2}_0$ (`filt.tex:587–592`). -/
theorem cor_s2_apply (m q l : ℕ) (A : Fin q → Fin q → MultiIndex m → JetSmoothRing m q) :
    gradedInteriorEuler m q 2 l (Submodule.Quotient.mk (formS2 m q l A)) =
      Submodule.Quotient.mk (formS2 m q l (fun α β I ↦
        ((1 : ℝ) / 2) • (A α β I + ((-1 : ℝ) ^ (l + 1)) • A β α I))) := by
  have hpair (α β : Fin q) (I : MultiIndex m) : gradedInteriorEulerAlg m q 2
      (A α β I • (contactForm α 0 * contactForm β I)) = ((1 : ℝ) / 2) • (A α β I •
      (contactForm α 0 * contactForm β I) + (((-1 : ℝ) ^ (MultiIndex.degree I + 1)) • A α β I) •
      (contactForm β 0 * contactForm α I)) := by
    have h := gradedInteriorEulerAlg_mul_prod (m := m) (q := q) (s := 1) (A α β I) α
      (fun _ ↦ β) (fun _ ↦ I)
    simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
      Fin.sum_univ_one, Fin.val_zero, zero_add, pow_one, neg_smul, one_smul, List.eraseIdx_zero,
      List.tail_cons, signedIteratedShiftDeriv_contactForm] at h
    rw [show ((1 : ℕ) + 1 : ℕ) = 2 from rfl] at h; rw [h]; congr 1
    simp only [smul_add, mul_smul_comm, smul_neg, neg_smul, pow_succ', neg_one_mul]
    rw [smul_comm (A α β I) ((-1 : ℝ) ^ MultiIndex.degree I), smul_assoc]
  apply (grTopVertFormZeroEquivHomog m q 2 l).injective; ext1; ext1
  rw [gradedInteriorEuler_eq_gradedInteriorEulerAlg, grTopVertFormZeroEquivHomog_mk_formS2,
    grTopVertFormZeroEquivHomog_mk_formS2, coe_formS2, coe_formS2, map_sum]
  simp_rw [map_sum, hpair, smul_add, Finset.sum_add_distrib]
  have hswap : (∑ α : Fin q, ∑ β : Fin q, ∑ I ∈ eqDegMultiIndices m l, ((1 : ℝ) / 2) •
        ((((-1 : ℝ) ^ (MultiIndex.degree I + 1)) • A α β I) •
          (contactForm β 0 * contactForm α I))) =
      ∑ α : Fin q, ∑ β : Fin q, ∑ I ∈ eqDegMultiIndices m l, ((1 : ℝ) / 2) •
        ((((-1 : ℝ) ^ (l + 1)) • A β α I) • (contactForm α 0 * contactForm β I)) := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun I hI ↦ by rw [mem_eqDegMultiIndices.mp hI]
  rw [hswap, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun I _ ↦ by simp only [add_smul,
    smul_assoc]

/-- Image of $\bar{I}_l$ on $\mathrm{Gr}^l \Omega^{m,2}_0$ (`filt.tex:593–594`). -/
theorem cor_s2_range (m q l : ℕ) :
    ∀ x : GrTopVertFormZero m q 2 l, x ∈ LinearMap.range (gradedInteriorEuler m q 2 l) ↔
      ∃ A, (∀ α β I, MultiIndex.degree I = l → A α β I = ((-1 : ℝ) ^ (l + 1)) • A β α I) ∧
        x = Submodule.Quotient.mk (formS2 m q l A) := fun x ↦ ⟨fun ⟨y, hy⟩ ↦ by
  subst hy; obtain ⟨B, rfl⟩ := exists_formS2_eq y
  exact ⟨_, fun α β I _ ↦ half_sign_involution (l + 1) (B α β I) (B β α I), cor_s2_apply m q l B⟩,
  fun ⟨A, hA, hx⟩ ↦ ⟨Submodule.Quotient.mk (formS2 m q l A), by
    rw [hx, cor_s2_apply]; exact congrArg Submodule.Quotient.mk <| formS2_congr fun α β I hI ↦ by
      rw [← hA α β I hI, ← two_smul ℝ (A α β I), smul_smul,
        show ((1 : ℝ) / 2) * 2 = 1 by norm_num, one_smul]⟩⟩

/-- Kernel of $\bar{I}_l$ on $\mathrm{Gr}^l \Omega^{m,2}_0$ (`filt.tex:595–596`). -/
theorem cor_s2_ker (m q l : ℕ) :
    ∀ x : GrTopVertFormZero m q 2 l, x ∈ LinearMap.ker (gradedInteriorEuler m q 2 l) ↔
      ∃ A, (∀ α β I, MultiIndex.degree I = l → A α β I = ((-1 : ℝ) ^ l) • A β α I) ∧
        x = Submodule.Quotient.mk (formS2 m q l A) := fun x ↦ ⟨fun hx ↦ by
  rw [LinearMap.mem_ker] at hx; obtain ⟨B, rfl⟩ := exists_formS2_eq x
  refine ⟨_, fun α β I _ ↦ half_sign_involution l (B α β I) (B β α I), ?_⟩
  rw [show Submodule.Quotient.mk (formS2 m q l B) = Submodule.Quotient.mk (formS2 m q l B) -
      gradedInteriorEuler m q 2 l (Submodule.Quotient.mk (formS2 m q l B)) from by rw [hx,
        sub_zero], cor_s2_apply, ← Submodule.Quotient.mk_sub, formS2_sub]
  exact congrArg Submodule.Quotient.mk <| formS2_congr fun α β I _ ↦ by
    rw [smul_add, pow_succ, mul_neg_one, neg_smul, smul_neg]; module,
  fun ⟨A, hA, hx⟩ ↦ by
    rw [hx, LinearMap.mem_ker, cor_s2_apply, formS2_eq_zero_of fun α β I hI ↦ by
      rw [pow_succ, mul_neg_one, neg_smul, ← hA α β I hI, add_neg_cancel, smul_zero],
      Submodule.Quotient.mk_zero]⟩

/-- At $l = 0$, every symmetric coefficient tensor gives `formS2 m q 0 A = 0`. -/
theorem formS2_zero_eq_zero_of_symm {m q : ℕ}
    {A : Fin q → Fin q → MultiIndex m → JetSmoothRing m q} (hA : ∀ α β, A α β 0 = A β α 0) :
    formS2 m q 0 A = 0 := by
  ext1; ext1; rw [coe_formS2, ZeroMemClass.coe_zero]
  let S₀ : ContactAlgebra m q :=
    ∑ α : Fin q, ∑ β : Fin q, A α β 0 • (contactForm α 0 * contactForm β 0)
  rw [show (∑ α : Fin q, ∑ β : Fin q, ∑ I ∈ eqDegMultiIndices m 0,
      A α β I • (contactForm α 0 * contactForm β I)) = S₀ by simp [S₀, eqDegMultiIndices_zero]]
  have hneg : S₀ = -S₀ := by
    conv_rhs => dsimp only [S₀]; rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun α _ ↦ ?_; conv_rhs => rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun β _ ↦ by
      rw [contactForm_mul_comm (m := m) (q := q) β α 0 0, smul_neg, neg_neg, hA β α]
  have h2 : (2 : ℝ) • S₀ = 0 := by
    rw [two_smul]; conv_lhs => { rhs; rw [hneg] }; exact add_neg_cancel S₀
  simpa [S₀, smul_smul] using congrArg (((1 : ℝ) / 2) • ·) h2

theorem gradedInteriorEuler_s2_zero_eq_id (m q : ℕ) :
    gradedInteriorEuler m q 2 0 = LinearMap.id := by
  refine LinearMap.ext fun x ↦ ?_; obtain ⟨A, rfl⟩ := exists_formS2_eq x
  rw [LinearMap.id_apply, cor_s2_apply]; symm
  rw [← sub_eq_zero, ← Submodule.Quotient.mk_sub, formS2_sub,
    formS2_zero_eq_zero_of_symm fun α β ↦ by
      simp only [zero_add, pow_one, neg_one_smul]; rw [smul_add, smul_neg, add_comm]; module,
    Submodule.Quotient.mk_zero]

/-- At $l \ge 1$, `formS2 m q l A` determines the coefficients $A^I_{\alpha\beta}$ uniquely. -/
theorem formS2_eq_zero_iff {m q l : ℕ} (hl : 1 ≤ l)
    (A : Fin q → Fin q → MultiIndex m → JetSmoothRing m q) :
    formS2 m q l A = 0 ↔ ∀ α β I, MultiIndex.degree I = l → A α β I = 0 := by
  refine ⟨fun h α β I hI ↦ ?_, formS2_eq_zero_of⟩
  have hlt : (⟨α, 0⟩ : ContactGen m q) < ⟨β, I⟩ := ContactGen.zero_lt_of_order_pos α
    (by simpa [hI] using lt_of_lt_of_le Nat.zero_lt_one hl)
  have hr := congrArg (fun ω : ContactAlgebra m q ↦ (contactAlgBasis m q).repr ω {⟨α, 0⟩, ⟨β, I⟩})
    (show ((formS2 m q l A).1 : ContactAlgebra m q) = 0 from by rw [h]; rfl)
  rw [coe_formS2, map_zero, Finsupp.zero_apply,
    repr_sum_contactPair_eq (eqDegMultiIndices m l) A (mem_eqDegMultiIndices.mpr hI) hlt] at hr
  have hI0 : I ≠ 0 := fun h0 ↦ by simp [h0] at hI; omega
  simpa [hI0] using hr

end CorollaryS2

/-! ### 4. Helmholtz conditions (`filt.tex:605–637`) -/
section Helmholtz

/-- Source $1$-form $\Delta = \sum_\alpha \Delta_\alpha \theta^\alpha$ (`filt.tex:609`). -/
noncomputable def sourceForm {m q : ℕ} (Δ : Fin q → JetSmoothRing m q) : TopVertForm m q 1 :=
  ⟨∑ α : Fin q, Δ α • contactForm α 0,
    Submodule.sum_mem _ fun α _ ↦ Submodule.smul_mem _ _ (contactForm_mem_exteriorPower_one α 0)⟩
@[simp] theorem coe_sourceForm {m q : ℕ} (Δ : Fin q → JetSmoothRing m q) :
    (sourceForm Δ : ContactAlgebra m q) = ∑ α : Fin q, Δ α • contactForm α 0 := by simp [sourceForm]

private theorem interiorEulerAlg_two_smul_pair_totalDeriv {m q : ℕ} (f : JetSmoothRing m q)
    (α β : Fin q) (I : MultiIndex m) :
    interiorEulerAlg 2 (f • (contactForm α 0 * contactForm β I)) =
      ((1 : ℝ) / 2) • (f • (contactForm α 0 * contactForm β I) -
        contactForm β 0 * signedIteratedFormTotalDeriv I (f • contactForm α 0)) := by
  by_cases heq : (⟨α, 0⟩ : ContactGen m q) = ⟨β, I⟩
  · cases heq; rw [contactForm_mul_self, smul_zero, map_zero, signedIteratedFormTotalDeriv_zero,
      mul_smul_comm, contactForm_mul_self, smul_zero, sub_zero, smul_zero]
  · have hT : ∀ S ∈ ((contactAlgBasis m q).repr (f • (contactForm α 0 * contactForm β I))).support,
        S ⊆ ({⟨α, 0⟩, ⟨β, I⟩} : Finset (ContactGen m q)) := fun S hS ↦ by
      rcases lt_trichotomy (⟨α, 0⟩ : ContactGen m q) ⟨β, I⟩ with hlt | h' | hgt
      · rw [contactForm_mul_eq_basis_of_lt hlt, map_smul, Module.Basis.repr_self,
          Finsupp.smul_single, smul_eq_mul, mul_one] at hS
        exact (Finset.mem_singleton.mp (Finsupp.support_single_subset hS)) ▸ Finset.Subset.rfl
      · exact absurd h' heq
      · rw [contactForm_mul_comm, smul_neg, map_neg, Finsupp.support_neg,
          contactForm_mul_eq_basis_of_lt hgt, map_smul, Module.Basis.repr_self,
          Finsupp.smul_single, smul_eq_mul, mul_one] at hS
        rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hS)]
        exact Finset.pair_comm (⟨β, I⟩ : ContactGen m q) ⟨α, 0⟩ ▸ Finset.Subset.rfl
    have hc1 : contactContract α 0 (f • (contactForm α 0 * contactForm β I)) =
        f • contactForm β I := by
      rw [LinearMap.map_smul, contactContract_contactForm_mul, contactContract_contactForm]
      simp [show ¬(β = α ∧ I = 0) from fun ⟨h1, h2⟩ ↦ heq (ContactGen.ext h1.symm h2.symm)]
    have hc2 : contactContract β I (f • (contactForm α 0 * contactForm β I)) =
        -(f • contactForm α 0) := by
      rw [LinearMap.map_smul, contactContract_contactForm_mul, contactContract_contactForm]
      simp [show ¬(α = β ∧ (0 : MultiIndex m) = I) from fun ⟨h1, h2⟩ ↦ heq (ContactGen.ext h1 h2)]
    rw [interiorEulerAlg_eq_sum_of_support 2 _ _ hT, Finset.sum_pair heq]
    change ((1 : ℝ) / ((2 : ℕ) : ℝ)) • _ = _
    rw [Nat.cast_ofNat, hc1, hc2, signedIteratedFormTotalDeriv_zero, map_neg, mul_neg,
      mul_smul_comm, sub_eq_add_neg]

private theorem higherEuler_eq_sum_leDeg {m q l : ℕ} (f : JetSmoothRing m q)
    (hf : ∀ (γ : Fin q) (K : MultiIndex m), l < MultiIndex.degree K → vertPartial γ K f = 0)
    (α : Fin q) (I : MultiIndex m) :
    higherEuler α I f = ∑ J ∈ (leDegMultiIndices m l).filter (fun J ↦ I ≤ J),
      (∏ i : Fin m, Nat.choose (J i) (I i)) •
        signedIteratedTotalDeriv (J - I) (vertPartial α J f) := by
  let S : Finset (Fin q × MultiIndex m) := Finset.univ ×ˢ leDegMultiIndices m l
  have himg : S.image Prod.snd = leDegMultiIndices m l := by
    ext K; simp only [S, Finset.mem_image, Finset.mem_product, Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, hp, hpe⟩ ↦ hpe ▸ hp, fun hK ↦ ⟨(α, K), hK, rfl⟩⟩
  rw [higherEuler_eq_sum_of_support α I f S fun p hp ↦ hf p.1 p.2 (not_le.mp fun hle ↦
    hp (Finset.mem_product.mpr ⟨Finset.mem_univ _, mem_leDegMultiIndices.mpr hle⟩)), himg]

/-- Exact higher-Euler expansion of $\delta_V \Delta$ of order $\le l$ (`filt.tex:627–628`,
with the overall $-\frac{1}{2}$ sign from $d_V(\theta^\alpha \wedge \Delta_\alpha) =
-\theta^\alpha \wedge d_V \Delta_\alpha$; see `counterexample_filt_tex_627_sign`). -/
theorem variationalDeriv_sourceForm_eq_higherEuler {m q l : ℕ} (Δ : Fin q → JetSmoothRing m q)
    (hord : ∀ (α β : Fin q) (I : MultiIndex m), l < MultiIndex.degree I →
      vertPartial β I (Δ α) = 0) :
    (variationalDeriv m q 1 (sourceForm Δ) : ContactAlgebra m q) =
      -(((1 : ℝ) / 2) • ∑ α : Fin q, ∑ β : Fin q, ∑ I ∈ leDegMultiIndices m l,
        (vertPartial β I (Δ α) - ((-1 : ℝ) ^ MultiIndex.degree I) • higherEuler α I (Δ β)) •
          (contactForm α 0 * contactForm β I)) := by
  have hvert : vertDeriv (sourceForm Δ : ContactAlgebra m q) = -∑ α : Fin q, ∑ β : Fin q,
      ∑ I ∈ leDegMultiIndices m l, vertPartial β I (Δ α) • (contactForm α 0 * contactForm β I) := by
    rw [coe_sourceForm, map_sum, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun α _ ↦ ?_
    let T : Finset (ContactGen m q) :=
      ((Finset.univ : Finset (Fin q)) ×ˢ leDegMultiIndices m l).image fun p ↦ ⟨p.1, p.2⟩
    have hv := vertDeriv_smul_basis_eq_sum (Δ α) {⟨α, 0⟩} T fun g hg ↦ hord α g.fiber g.jet
      (not_le.mp fun hle ↦ hg (Finset.mem_image.mpr ⟨(g.fiber, g.jet),
        Finset.mem_product.mpr ⟨Finset.mem_univ _, mem_leDegMultiIndices.mpr hle⟩, rfl⟩))
    rw [contactAlgBasis_singleton] at hv
    rw [hv, Finset.sum_image (fun _ _ _ _ h ↦ Prod.ext (congrArg ContactGen.fiber h)
      (congrArg ContactGen.jet h)), Finset.sum_product, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun β _ ↦ ?_; rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun I _ ↦ by rw [mul_smul_comm, contactForm_mul_comm, smul_neg]
  rw [variationalDeriv_apply, coe_interiorEuler, coe_vertDerivTop, hvert, map_neg]; congr 1
  rw [show (1 : ℕ) + 1 = 2 from rfl, map_sum]
  simp_rw [map_sum, interiorEulerAlg_two_smul_pair_totalDeriv, ← Finset.smul_sum]; congr 1
  simp_rw [sub_smul, Finset.sum_sub_distrib]; congr 1
  have hreidx (α β : Fin q) : ∑ I ∈ leDegMultiIndices m l,
        contactForm β 0 * signedIteratedFormTotalDeriv I (vertPartial β I (Δ α) • contactForm α 0) =
      ∑ J ∈ leDegMultiIndices m l, (((-1 : ℝ) ^ MultiIndex.degree J) •
        ∑ I ∈ (leDegMultiIndices m l).filter (fun I ↦ J ≤ I),
          (∏ i : Fin m, Nat.choose (I i) (J i)) •
            signedIteratedTotalDeriv (I - J) (vertPartial β I (Δ α))) •
        (contactForm β 0 * contactForm α J) := by
    have hinner (I : MultiIndex m) (hI : I ∈ leDegMultiIndices m l) : contactForm β 0 *
          signedIteratedFormTotalDeriv I (vertPartial β I (Δ α) • contactForm α 0) =
        ∑ J ∈ (leDegMultiIndices m l).filter (· ≤ I),
          ((∏ i : Fin m, Nat.choose (I i) (J i)) • (((-1 : ℝ) ^ MultiIndex.degree J) •
            signedIteratedTotalDeriv (I - J) (vertPartial β I (Δ α)))) •
            (contactForm β 0 * contactForm α J) := by
      rw [signedIteratedFormTotalDeriv_smul_contactForm, Finset.mul_sum]
      refine Finset.sum_nbij' (fun K ↦ I - K) (fun J ↦ I - J)
        (fun K hK ↦ Finset.mem_filter.mpr ⟨mem_leDegMultiIndices.mpr <| ((MultiIndex.degree_sub
          (MultiIndex.mem_iicFinset_iff.mp hK)).symm ▸ Nat.sub_le _ _).trans
          (mem_leDegMultiIndices.mp hI), fun i ↦ Nat.sub_le _ _⟩)
        (fun J _ ↦ MultiIndex.mem_iicFinset_iff.mpr fun i ↦ Nat.sub_le _ _)
        (fun K hK ↦ funext fun i ↦ Nat.sub_sub_self (MultiIndex.mem_iicFinset_iff.mp hK i))
        (fun J hJ ↦ funext fun i ↦ Nat.sub_sub_self ((Finset.mem_filter.mp hJ).2 i))
        fun K hK ↦ by
          have hKI := MultiIndex.mem_iicFinset_iff.mp hK
          rw [signedIteratedShiftDeriv_contactForm, zero_add, mul_smul_comm, mul_smul_comm,
            mul_smul_comm, smul_comm (signedIteratedTotalDeriv K _)
              ((-1 : ℝ) ^ MultiIndex.degree (I - K)),
            show I - (I - K) = K from funext fun i ↦ Nat.sub_sub_self (hKI i),
            Finset.prod_congr rfl fun i _ ↦ (Nat.choose_symm (hKI i)).symm]
          simp only [Pi.sub_apply, smul_assoc]
    rw [Finset.sum_congr rfl hinner]; conv_lhs => arg 2; ext I; rw [Finset.sum_filter]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun J _ ↦ ?_
    rw [← Finset.sum_filter, Finset.smul_sum, Finset.sum_smul]
    exact Finset.sum_congr rfl fun I _ ↦ by
      rw [smul_comm ((-1 : ℝ) ^ MultiIndex.degree J) (∏ i : Fin m, Nat.choose (I i) (J i)),
        smul_assoc]
  simp_rw [hreidx]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr
    rfl fun β _ ↦ Finset.sum_congr rfl fun J _ ↦ by
      rw [higherEuler_eq_sum_leDeg (Δ β) (fun γ K hK ↦ hord β γ K hK) α J]

private theorem higherEuler_of_order_gt {m q l : ℕ} (f : JetSmoothRing m q)
    (hf : ∀ (γ : Fin q) (K : MultiIndex m), l < MultiIndex.degree K → vertPartial γ K f = 0)
    (α : Fin q) {I : MultiIndex m} (hI : l < MultiIndex.degree I) : higherEuler α I f = 0 := by
  rw [higherEuler_eq_sum_leDeg f hf α I]; exact Finset.sum_eq_zero fun J hJ ↦ by
    have hm := Finset.mem_filter.mp hJ; have := mem_leDegMultiIndices.mp hm.1
    have hle : MultiIndex.degree I ≤ MultiIndex.degree J := Finset.sum_le_sum fun i _ ↦ hm.2 i
    omega

private theorem sum_signedIteratedTotalDeriv_antisymm_of_helmholtz {m q l : ℕ}
    (Δ : Fin q → JetSmoothRing m q)
    (hord : ∀ (α β : Fin q) (I : MultiIndex m), l < MultiIndex.degree I → vertPartial β I (Δ α) = 0)
    (hpos : ∀ (α β : Fin q) (I : MultiIndex m), I ≠ 0 →
      vertPartial β I (Δ α) = ((-1 : ℝ) ^ MultiIndex.degree I) • higherEuler α I (Δ β))
    (α β : Fin q) :
    (∑ I ∈ (leDegMultiIndices m l).erase 0, signedIteratedTotalDeriv I (vertPartial α I (Δ β))) =
      -(∑ J ∈ (leDegMultiIndices m l).erase 0,
        signedIteratedTotalDeriv J (vertPartial β J (Δ α))) := by
  let Epos := (leDegMultiIndices m l).erase 0
  have h1 : (∑ I ∈ Epos, signedIteratedTotalDeriv I (vertPartial α I (Δ β))) =
      ∑ I ∈ Epos, iteratedTotalDeriv I (higherEuler β I (Δ α)) :=
    Finset.sum_congr rfl fun I hI ↦ by
      rw [hpos β α I (Finset.mem_erase.mp hI).1, LinearMap.map_smul, signedIteratedTotalDeriv_apply,
        smul_smul, ← pow_add, ← two_mul, pow_mul, show (-1 : ℝ) ^ 2 = 1 by norm_num, one_pow,
        one_smul]
  have h2 : (∑ I ∈ Epos, iteratedTotalDeriv I (higherEuler β I (Δ α))) = ∑ I ∈ Epos,
      ∑ J ∈ Epos, if I ≤ J then ((J.choose I : ℝ) * (-1 : ℝ) ^ MultiIndex.degree (J - I)) •
        iteratedTotalDeriv J (vertPartial β J (Δ α)) else 0 :=
    Finset.sum_congr rfl fun I hI ↦ by
      rw [higherEuler_eq_sum_leDeg (Δ α) (fun γ K hK ↦ hord α γ K hK) β I, map_sum,
        ← Finset.sum_filter, show Epos.filter (fun J ↦ I ≤ J) =
          (leDegMultiIndices m l).filter (fun J ↦ I ≤ J) from by
        ext J; simp only [Epos, Finset.mem_filter, Finset.mem_erase, ne_eq, and_assoc]
        exact ⟨fun ⟨_, h⟩ ↦ h, fun ⟨h1, h2⟩ ↦
          ⟨fun h0 ↦ (Finset.mem_erase.mp hI).1 (le_antisymm (h0 ▸ h2) zero_le), h1, h2⟩⟩]
      refine Finset.sum_congr rfl fun J hJ ↦ ?_
      rw [map_nsmul, signedIteratedTotalDeriv_apply, LinearMap.map_smul, ← iteratedTotalDeriv_add,
        show I + (J - I) = J from funext fun i ↦ Nat.add_sub_of_le ((Finset.mem_filter.mp hJ).2 i),
        ← MultiIndex.choose_def, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  rw [h1, h2, Finset.sum_comm, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun J hJ ↦ ?_
  rw [← Finset.sum_filter, show Epos.filter (fun I ↦ I ≤ J) =
    (MultiIndex.iicFinset J).erase 0 from by
    ext I; simp only [Epos, Finset.mem_filter, Finset.mem_erase, MultiIndex.mem_iicFinset_iff]
    exact ⟨fun ⟨h1, h⟩ ↦ ⟨h1.1, h⟩, fun ⟨h1, h⟩ ↦ ⟨⟨h1, mem_leDegMultiIndices.mpr
      ((Finset.sum_le_sum fun i _ ↦ h i).trans (mem_leDegMultiIndices.mp
        (Finset.mem_erase.mp hJ).2))⟩, h⟩⟩, ← Finset.sum_smul]
  have hbin := MultiIndex.monomial_add (fun _ : Fin m ↦ (1 : ℝ)) (fun _ : Fin m ↦ (-1 : ℝ)) J
  rw [show (fun _ : Fin m ↦ (1 : ℝ)) + (fun _ : Fin m ↦ (-1 : ℝ)) = 0 from funext fun _ ↦
      add_neg_cancel 1, MultiIndex.monomial_zero_left,
    ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (Finset.mem_erase.mp hJ).1] at hbin
  have hsum_bin : ∑ I ∈ MultiIndex.iicFinset J,
      ((J.choose I : ℝ) * ((-1 : ℝ) ^ MultiIndex.degree (J - I))) = 0 := by
    rw [hbin]; refine Finset.sum_congr rfl fun I _ ↦ ?_
    rw [show (fun _ : Fin m ↦ (1 : ℝ)) = 1 from rfl, MultiIndex.monomial_one_left, mul_one,
      show (fun _ : Fin m ↦ (-1 : ℝ)) = (-1 : ℝ) • 1 from funext fun _ ↦ by simp,
      MultiIndex.monomial_smul, MultiIndex.monomial_one_left, mul_one]
  rw [← Finset.add_sum_erase _ _ (MultiIndex.zero_mem_iicFinset J), MultiIndex.choose_zero_right,
    Nat.cast_one, one_mul, show J - (0 : MultiIndex m) = J from funext fun _ ↦ Nat.sub_zero _]
    at hsum_bin
  rw [eq_neg_of_add_eq_zero_right hsum_bin, neg_smul, signedIteratedTotalDeriv_apply]

/-- Equivalence between $\delta_V \Delta = 0$ and the Helmholtz conditions for $|I| \le l$
(`filt.tex:634–636`), including the $I = 0$ antisymmetry deduction. -/
theorem variationalDeriv_sourceForm_eq_zero_iff_helmholtz {m q l : ℕ}
    (Δ : Fin q → JetSmoothRing m q)
    (hord : ∀ (α β : Fin q) (I : MultiIndex m), l < MultiIndex.degree I →
      vertPartial β I (Δ α) = 0) :
    variationalDeriv m q 1 (sourceForm Δ) = 0 ↔ ∀ (α β : Fin q) (I : MultiIndex m),
      MultiIndex.degree I ≤ l →
      vertPartial β I (Δ α) = ((-1 : ℝ) ^ MultiIndex.degree I) • higherEuler α I (Δ β) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hcoe : (variationalDeriv m q 1 (sourceForm Δ) : ContactAlgebra m q) = 0 := by rw [h]; rfl
    rw [variationalDeriv_sourceForm_eq_higherEuler Δ hord] at hcoe
    let C : Fin q → Fin q → MultiIndex m → JetSmoothRing m q := fun α β I ↦
      vertPartial β I (Δ α) - ((-1 : ℝ) ^ MultiIndex.degree I) • higherEuler α I (Δ β)
    have hsum0 : ∑ α : Fin q, ∑ β : Fin q, ∑ I ∈ leDegMultiIndices m l,
        C α β I • (contactForm α 0 * contactForm β I) = 0 := by
      simpa [C, smul_neg, neg_smul, smul_smul] using congrArg ((-(2 : ℝ)) • ·) hcoe
    have hC_pos (α β : Fin q) (I : MultiIndex m) (hIne : I ≠ 0) : C α β I = 0 := by
      by_cases hI : MultiIndex.degree I ≤ l
      · have hpos : 0 < MultiIndex.degree I := Nat.pos_of_ne_zero fun h0 ↦
          hIne (MultiIndex.degree_eq_zero_iff.mp h0)
        have hlt : (⟨α, 0⟩ : ContactGen m q) < ⟨β, I⟩ :=
          ContactGen.zero_lt_of_order_pos α (by simpa using hpos)
        have hr := congrArg (fun ω : ContactAlgebra m q ↦
          (contactAlgBasis m q).repr ω {⟨α, 0⟩, ⟨β, I⟩}) hsum0
        rw [map_zero, Finsupp.zero_apply, repr_sum_contactPair_eq
          (leDegMultiIndices m l) C (mem_leDegMultiIndices.mpr hI) hlt] at hr
        simpa [hIne] using hr
      · simp [C, hord α β I (not_le.mp hI),
          higherEuler_of_order_gt (Δ β) (fun γ K hK ↦ hord β γ K hK) α (not_le.mp hI)]
    have hlt_symm {α β : Fin q} (hab : α < β) : C α β 0 = C β α 0 := by
      have hlt : (⟨α, 0⟩ : ContactGen m q) < ⟨β, 0⟩ :=
        Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl, Prod.Lex.toLex_lt_toLex.mpr (Or.inl hab)⟩)
      have hr := congrArg (fun ω : ContactAlgebra m q ↦
        (contactAlgBasis m q).repr ω {⟨α, 0⟩, ⟨β, 0⟩}) hsum0
      rw [map_zero, Finsupp.zero_apply, repr_sum_contactPair_eq (leDegMultiIndices m l) C
        (zero_mem_leDegMultiIndices m l) hlt] at hr
      exact sub_eq_zero.mp (by simpa using hr)
    have hC0_symm (α β : Fin q) : C α β 0 = C β α 0 :=
      (lt_trichotomy α β).elim hlt_symm fun h ↦ h.elim (· ▸ rfl) fun h ↦ (hlt_symm h).symm
    have hC_exp (α' β' : Fin q) : C α' β' 0 = vertPartial β' 0 (Δ α') - vertPartial α' 0 (Δ β') -
        ∑ J ∈ (leDegMultiIndices m l).erase 0,
          signedIteratedTotalDeriv J (vertPartial α' J (Δ β')) := by
      dsimp only [C]; rw [MultiIndex.degree_zero, pow_zero, one_smul,
        higherEuler_eq_sum_leDeg (Δ β') (fun γ K hK ↦ hord β' γ K hK) α' 0,
        Finset.filter_true_of_mem fun _ _ _ ↦ Nat.zero_le _,
        ← Finset.add_sum_erase _ _ (zero_mem_leDegMultiIndices m l)]
      simp only [signedIteratedTotalDeriv_zero, Pi.zero_apply,
        show ∀ x : MultiIndex m, x - 0 = x from fun _ ↦ funext fun _ ↦ Nat.sub_zero _,
        Nat.choose_zero_right, Finset.prod_const_one, one_smul]
      abel
    have hS := sum_signedIteratedTotalDeriv_antisymm_of_helmholtz Δ hord
      (fun α β I hI ↦ sub_eq_zero.mp (hC_pos α β I hI))
    intro α β I _; by_cases hI0 : I = 0
    · subst hI0
      have hC0_anti (u v : Fin q) : C u v 0 = -C v u 0 := by
        rw [eq_neg_iff_add_eq_zero, hC_exp u v, hC_exp v u, hS u v]; abel
      have h2 : (2 : ℝ) • C α β 0 = 0 := by
        rw [two_smul]; conv_lhs => { rhs; rw [(hC0_symm α β).trans (hC0_anti β α)] }
        exact add_neg_cancel _
      have h1 := congrArg (((1 : ℝ) / 2) • ·) h2
      rw [smul_smul, show (1 : ℝ) / 2 * 2 = 1 by norm_num, one_smul, smul_zero] at h1
      exact sub_eq_zero.mp h1
    · exact sub_eq_zero.mp (hC_pos α β I hI0)
  · ext1; rw [ZeroMemClass.coe_zero, variationalDeriv_sourceForm_eq_higherEuler Δ hord]
    rw [Finset.sum_eq_zero fun α _ ↦ Finset.sum_eq_zero fun β _ ↦ Finset.sum_eq_zero fun I hI ↦
      by rw [h α β I (mem_leDegMultiIndices.mp hI), sub_self, zero_smul], smul_zero, neg_zero]

/-- Any Euler–Lagrange form $\Delta = \delta_V \lambda$ satisfies the Helmholtz conditions. -/
theorem helmholtz_of_eulerLagrange {m q : ℕ} {Δ : Fin q → JetSmoothRing m q}
    {lam : JetSmoothRing m q}
    (hEL : sourceForm Δ = variationalDeriv m q 0 (topVertFormZeroOfRing lam)) :
    ∀ (α β : Fin q) (I : MultiIndex m),
      vertPartial β I (Δ α) = ((-1 : ℝ) ^ MultiIndex.degree I) • higherEuler α I (Δ β) := by
  classical
  choose S hS using fun α : Fin q ↦ exists_finset_vertPartial_eq_zero (Δ α)
  let l₀ : ℕ := Finset.univ.sup fun α ↦ (S α).sup fun p ↦ MultiIndex.degree p.2
  have hord (α β : Fin q) (I : MultiIndex m) (hI : l₀ < MultiIndex.degree I) :
      vertPartial β I (Δ α) = 0 := hS α (β, I) fun hp ↦ by
    have h1 := Finset.le_sup (f := fun p : Fin q × MultiIndex m ↦ MultiIndex.degree p.2) hp
    have h2 := Finset.le_sup (f := fun α : Fin q ↦ (S α).sup fun p ↦ MultiIndex.degree p.2)
      (Finset.mem_univ α)
    dsimp only at h1; omega
  have hhelm := (variationalDeriv_sourceForm_eq_zero_iff_helmholtz Δ hord).mp
    (hEL ▸ variationalDeriv_comp_variationalDeriv _)
  intro α β I; by_cases hI : MultiIndex.degree I ≤ l₀
  · exact hhelm α β I hI
  · rw [hord α β I (not_le.mp hI),
      higherEuler_of_order_gt (Δ β) (fun γ K hK ↦ hord β γ K hK) α (not_le.mp hI), smul_zero]

private theorem repr_contactForm_zero_mul_eq_zero_of_ne_deg {m q : ℕ} (α β : Fin q)
    (I : MultiIndex m) {S : Finset (ContactGen m q)} (hS : jetOrderSet S ≠ MultiIndex.degree I) :
    (contactAlgBasis m q).repr (contactForm α 0 * contactForm β I) S = 0 := by
  by_cases hlt : (⟨α, 0⟩ : ContactGen m q) < ⟨β, I⟩
  · rw [show contactForm α 0 * contactForm β I =
      contactAlgBasis m q {⟨α, 0⟩, ⟨β, I⟩} from contactForm_mul_eq_basis_of_lt hlt,
      Module.Basis.repr_self, Finsupp.single_apply]
    refine ite_eq_right_iff.mpr fun hEq ↦ absurd ?_ hS
    rw [← hEq, jetOrderSet_def, Finset.sum_pair hlt.ne]; simp
  · by_cases heq : (⟨α, 0⟩ : ContactGen m q) = ⟨β, I⟩
    · cases heq; rw [contactForm_mul_self, map_zero, Finsupp.zero_apply]
    · have hgt : (⟨β, I⟩ : ContactGen m q) < ⟨α, 0⟩ := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
      rw [contactForm_mul_comm, show contactForm β I * contactForm α 0 =
        contactAlgBasis m q {⟨β, I⟩, ⟨α, 0⟩} from contactForm_mul_eq_basis_of_lt hgt,
        map_neg, Finsupp.neg_apply, Module.Basis.repr_self, Finsupp.single_apply]
      have h0 : (if ({⟨β, I⟩, ⟨α, 0⟩} : Finset (ContactGen m q)) = S then
          (1 : JetSmoothRing m q) else 0) = 0 := ite_eq_right_iff.mpr fun hEq ↦ absurd (by
        rw [← hEq, jetOrderSet_def, Finset.sum_pair hgt.ne]; simp) hS
      rw [h0, neg_zero]

/-- Homogeneous degree-$k$ component $\mu_k$ of $\delta_V \Delta$ (`filt.tex:630–632`, with the
repaired overall $-\frac{1}{2}$ sign from $d_V(\theta^\alpha \wedge \Delta_\alpha) =
-\theta^\alpha \wedge d_V \Delta_\alpha$). -/
theorem variationalDeriv_sourceForm_projHomog {m q l k : ℕ} (hk : k ≤ l)
    (Δ : Fin q → JetSmoothRing m q)
    (hord : ∀ (α β : Fin q) (I : MultiIndex m), l < MultiIndex.degree I →
      vertPartial β I (Δ α) = 0) :
    (projSupport m q 2 (fun S ↦ jetOrderSet S = k)
        (variationalDeriv m q 1 (sourceForm Δ)) : ContactAlgebra m q) =
      -(((1 : ℝ) / 2) • ∑ α : Fin q, ∑ β : Fin q, ∑ I ∈ eqDegMultiIndices m k,
        (vertPartial β I (Δ α) - ((-1 : ℝ) ^ k) • higherEuler α I (Δ β)) •
          (contactForm α 0 * contactForm β I)) := by
  apply (contactAlgBasis m q).repr.injective
  ext S
  rw [repr_projSupport, variationalDeriv_sourceForm_eq_higherEuler Δ hord]
  have hrepr_sum : ∀ (K : Finset (MultiIndex m))
      (C : Fin q → Fin q → MultiIndex m → JetSmoothRing m q),
      (contactAlgBasis m q).repr
        (-(((1 : ℝ) / 2) • ∑ α : Fin q, ∑ β : Fin q, ∑ I ∈ K,
          C α β I • (contactForm α 0 * contactForm β I))) S =
        -(((1 : ℝ) / 2) • ∑ α : Fin q, ∑ β : Fin q, ∑ I ∈ K,
          C α β I * (contactAlgBasis m q).repr (contactForm α 0 * contactForm β I) S) := by
    intro K C
    rw [map_neg, Finsupp.coe_neg, Pi.neg_apply,
      show (contactAlgBasis m q).repr (((1 : ℝ) / 2) • _) =
        ((1 : ℝ) / 2) • (contactAlgBasis m q).repr _ from
          LinearMap.map_smul_of_tower (contactAlgBasis m q).repr.toLinearMap _ _,
      Finsupp.coe_smul, Pi.smul_apply]
    simp only [map_sum, Finsupp.coe_finsetSum, Finset.sum_apply, map_smul, Finsupp.coe_smul,
      Pi.smul_apply, smul_eq_mul]
  rw [hrepr_sum, hrepr_sum]
  by_cases hSk : jetOrderSet S = k
  · simp only [hSk, ↓reduceIte]; congr 2
    refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
    have hsub : eqDegMultiIndices m k ⊆ leDegMultiIndices m l := fun I hI ↦
      mem_leDegMultiIndices.mpr ((mem_eqDegMultiIndices.mp hI).le.trans hk)
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun I hI ↦ by rw [mem_eqDegMultiIndices.mp hI]
    · intro I _ hInot
      have hne : jetOrderSet S ≠ MultiIndex.degree I := fun h ↦
        hInot (mem_eqDegMultiIndices.mpr (hSk.symm.trans h).symm)
      rw [repr_contactForm_zero_mul_eq_zero_of_ne_deg α β I hne, mul_zero]
  · simp only [hSk, ↓reduceIte]
    symm
    have hsum0 : (∑ α : Fin q, ∑ β : Fin q, ∑ I ∈ eqDegMultiIndices m k,
        (vertPartial β I (Δ α) - ((-1 : ℝ) ^ k) • higherEuler α I (Δ β)) *
          (contactAlgBasis m q).repr (contactForm α 0 * contactForm β I) S) = 0 :=
      Finset.sum_eq_zero fun α _ ↦ Finset.sum_eq_zero fun β _ ↦ Finset.sum_eq_zero fun I hI ↦ by
        rw [repr_contactForm_zero_mul_eq_zero_of_ne_deg α β I
          (by rw [mem_eqDegMultiIndices.mp hI]; exact hSk), mul_zero]
    rw [hsum0, smul_zero, neg_zero]

/-- Top homogeneous degree-$l$ component $\mu_l$ of $\delta_V \Delta$ (`filt.tex:620–621`, with the
repaired overall $-\frac{1}{2}$ sign and relative sign $-(-1)^l = +(-1)^{l+1}$; see
`counterexample_filt_tex_620_sign`). -/
theorem variationalDeriv_sourceForm_projHomog_top {m q l : ℕ} (Δ : Fin q → JetSmoothRing m q)
    (hord : ∀ (α β : Fin q) (I : MultiIndex m), l < MultiIndex.degree I →
      vertPartial β I (Δ α) = 0) :
    (projSupport m q 2 (fun S ↦ jetOrderSet S = l)
        (variationalDeriv m q 1 (sourceForm Δ)) : ContactAlgebra m q) =
      -(((1 : ℝ) / 2) • ∑ α : Fin q, ∑ β : Fin q, ∑ I ∈ eqDegMultiIndices m l,
        (vertPartial β I (Δ α) - ((-1 : ℝ) ^ l) • vertPartial α I (Δ β)) •
          (contactForm α 0 * contactForm β I)) := by
  rw [variationalDeriv_sourceForm_projHomog le_rfl Δ hord]
  congr 2; refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦
    Finset.sum_congr rfl fun I hI ↦ ?_
  have hdeg : MultiIndex.degree I = l := mem_eqDegMultiIndices.mp hI
  have heq : higherEuler α I (Δ β) = vertPartial α I (Δ β) := by
    rw [higherEuler_eq_sum_leDeg (Δ β) (fun γ K hK ↦ hord β γ K hK) α I]
    have hfilt : (leDegMultiIndices m l).filter (fun J ↦ I ≤ J) = {I} := by
      ext J; simp only [Finset.mem_filter, mem_leDegMultiIndices, Finset.mem_singleton]
      constructor
      · rintro ⟨hJle, hIJ⟩
        have hsum : ∑ i : Fin m, J i ≤ ∑ i : Fin m, I i := by
          rw [← MultiIndex.degree_def J, ← MultiIndex.degree_def I, hdeg]; exact hJle
        exact funext fun i ↦ le_antisymm (by
          by_contra hgt
          have hlt : I i < J i := not_le.mp hgt
          have : ∑ k : Fin m, I k < ∑ k : Fin m, J k :=
            Finset.sum_lt_sum (fun k _ ↦ hIJ k) ⟨i, Finset.mem_univ i, hlt⟩
          omega) (hIJ i)
      · rintro rfl; exact ⟨hdeg.le, le_rfl⟩
    rw [hfilt, Finset.sum_singleton]
    have hsub : I - I = 0 := funext fun i ↦ Nat.sub_self (I i)
    simp [hsub]
  rw [heq]

end Helmholtz

section NonDegenerateWitnesses

/-- Concrete variational source form (Euler–Lagrange form of $\lambda = \frac{1}{2} u_x^2$ on
$J^\infty(\mathbb{R}, \mathbb{R})$) satisfying $\delta_V \Delta_{\mathrm{var}} = 0$, together with
a non-variational source form $\Delta_{\mathrm{non}} = u_x \theta^0$ satisfying
$\delta_V \Delta_{\mathrm{non}} \neq 0$. -/
theorem witness_helmholtz_variational_and_nonvariational :
    let e0 : MultiIndex 1 := Pi.single 0 1
    let lam : JetSmoothRing 1 1 := ((1 : ℝ) / 2) • (jetCoord 0 e0 * jetCoord 0 e0)
    let Δ_var : Fin 1 → JetSmoothRing 1 1 := fun _ ↦ -(jetCoord 0 (e0 + e0))
    let Δ_non : Fin 1 → JetSmoothRing 1 1 := fun _ ↦ jetCoord 0 e0
    sourceForm Δ_var = variationalDeriv 1 1 0 (topVertFormZeroOfRing lam) ∧
      variationalDeriv 1 1 1 (sourceForm Δ_var) = 0 ∧
      variationalDeriv 1 1 1 (sourceForm Δ_non) ≠ 0 ∧ Δ_var ≠ 0 := by
  intro e0 lam Δ_var Δ_non
  have he_lam : higherEuler (0 : Fin 1) (0 : MultiIndex 1) lam = -(jetCoord 0 (e0 + e0)) := by
    let S : Finset (Fin 1 × MultiIndex 1) := {(0, e0)}
    have hS : ∀ p ∉ S, vertPartial p.1 p.2 lam = 0 := fun ⟨α, K⟩ hp ↦ by
      have hne : ¬(0 = α ∧ e0 = K) := fun ⟨h1, h2⟩ ↦
        hp (Finset.mem_singleton.mpr (Prod.ext h1.symm h2.symm))
      simp only [lam, vertPartial_smul, vertPartial_mul, vertPartial_jetCoord, ite_eq_right_iff.mpr
        (fun h ↦ absurd h hne), mul_zero, zero_mul, add_zero, smul_zero]
    rw [higherEuler_eq_sum_of_support 0 0 lam S hS, show (S.image Prod.snd).filter
      (fun J : MultiIndex 1 ↦ 0 ≤ J) = {e0} by ext J; simp [S], Finset.sum_singleton]
    have hvp : vertPartial 0 e0 lam = jetCoord 0 e0 := by
      simp [lam, vertPartial_mul, vertPartial_jetCoord, ← two_smul ℝ, smul_smul]
    rw [hvp, show e0 - (0 : MultiIndex 1) = e0 from funext fun _ ↦ Nat.sub_zero _,
      show (∏ i : Fin 1, Nat.choose (e0 i) ((0 : MultiIndex 1) i)) = 1 by simp, one_smul,
      signedIteratedTotalDeriv_apply, show MultiIndex.degree e0 = 1 by simp [e0], pow_one,
      neg_one_smul]
    dsimp only [e0]; rw [iteratedTotalDeriv_single, totalDerivOp_jetCoord]
  have hEL : sourceForm Δ_var = variationalDeriv 1 1 0 (topVertFormZeroOfRing lam) := by
    ext1; rw [coe_sourceForm, coe_variationalDeriv_zero_eq_higherEuler, Fin.sum_univ_one,
      Fin.sum_univ_one, he_lam]
  refine ⟨hEL, hEL ▸ variationalDeriv_comp_variationalDeriv _, ?_, ?_⟩
  · intro hv
    have hord (α β : Fin 1) (I : MultiIndex 1) (hI : 1 < MultiIndex.degree I) :
        vertPartial β I (Δ_non α) = 0 := by
      rw [show Δ_non α = jetCoord 0 e0 from rfl, vertPartial_jetCoord]
      exact ite_eq_right_iff.mpr fun ⟨_, h2⟩ ↦ by
        have := congrArg MultiIndex.degree h2; simp [e0] at this; omega
    have hhelm := (variationalDeriv_sourceForm_eq_zero_iff_helmholtz Δ_non hord).mp hv 0 0 e0
      (by simp [e0])
    rw [show vertPartial (0 : Fin 1) e0 (Δ_non 0) = 1 by simp [Δ_non, vertPartial_jetCoord],
      show ((-1 : ℝ) ^ MultiIndex.degree e0) • higherEuler (0 : Fin 1) e0 (Δ_non 0) = -1 by
        simp [Δ_non, e0, higherEuler_jetCoord]] at hhelm
    have h2 : ((2 : ℝ) • (1 : JetSmoothRing 1 1)) = 0 := by
      rw [two_smul]; conv_rhs => { rw [← add_neg_cancel (1 : JetSmoothRing 1 1)] }
      exact congrArg ((1 : JetSmoothRing 1 1) + ·) hhelm
    exact (one_ne_zero (α := JetSmoothRing 1 1))
      (by simpa [smul_smul] using congrArg (((1 : ℝ) / 2) • ·) h2)
  · intro h0; have hv := congrArg (vertPartial (0 : Fin 1) (e0 + e0)) (congrFun h0 0)
    simp [Δ_var, vertPartial_jetCoord] at hv

/-- Counterexample to the literal overall $+\frac{1}{2}$ sign in `filt.tex:627–628`
(`arXiv:2512.24931v1`): for $\Delta = u_x \theta^0$ of order $l = 1$ on
$J^\infty(\mathbb{R}, \mathbb{R})$, $\delta_V \Delta$ equals the negative of the unsigned display
and is nonzero. -/
theorem counterexample_filt_tex_627_sign :
    let e0 : MultiIndex 1 := Pi.single 0 1
    let Δ : Fin 1 → JetSmoothRing 1 1 := fun _ ↦ jetCoord 0 e0
    (∀ (α β : Fin 1) (I : MultiIndex 1), 1 < MultiIndex.degree I → vertPartial β I (Δ α) = 0) ∧
      (variationalDeriv 1 1 1 (sourceForm Δ) : ContactAlgebra 1 1) ≠
        ((1 : ℝ) / 2) • ∑ α : Fin 1, ∑ β : Fin 1, ∑ I ∈ leDegMultiIndices 1 1,
          (vertPartial β I (Δ α) - ((-1 : ℝ) ^ MultiIndex.degree I) • higherEuler α I (Δ β)) •
            (contactForm α 0 * contactForm β I) := by
  intro e0 Δ
  have hord : ∀ (α β : Fin 1) (I : MultiIndex 1), 1 < MultiIndex.degree I →
      vertPartial β I (Δ α) = 0 := fun α β I hI ↦ by
    rw [show Δ α = jetCoord 0 e0 from rfl, vertPartial_jetCoord]
    exact ite_eq_right_iff.mpr fun ⟨_, h2⟩ ↦ by
      have := congrArg MultiIndex.degree h2; simp [e0] at this; omega
  refine ⟨hord, fun heq ↦ ?_⟩
  have hneg := variationalDeriv_sourceForm_eq_higherEuler Δ hord
  have h2 : (2 : ℝ) • (variationalDeriv 1 1 1 (sourceForm Δ) : ContactAlgebra 1 1) = 0 := by
    rw [two_smul]; conv_lhs => rhs; rw [hneg]
    rw [heq, add_neg_cancel]
  have h0 : variationalDeriv 1 1 1 (sourceForm Δ) = 0 := by
    ext1; simpa [smul_smul] using congrArg (((1 : ℝ) / 2) • ·) h2
  exact witness_helmholtz_variational_and_nonvariational.2.2.1 h0

/-- Counterexample to the literal $+(-1)^l$ sign in the top graded component $\mu_l$ at
`filt.tex:620–621` (`arXiv:2512.24931v1`): for $m = 1$, $q = 2$, $l = 1$, and the variational
source form $\Delta = (u^1_x, -u^0_x)$ of $\lambda = u^0 u^1_x$, we have $\delta_V \Delta = 0$
(hence $\mu_1 = 0$), whereas the literal `filt.tex:620–621` expression with $+(-1)^1$ is nonzero. -/
theorem counterexample_filt_tex_620_sign :
    let e0 : MultiIndex 1 := Pi.single 0 1
    let Δ : Fin 2 → JetSmoothRing 1 2 := ![jetCoord 1 e0, -(jetCoord 0 e0)]
    (∀ (α β : Fin 2) (I : MultiIndex 1), 1 < MultiIndex.degree I → vertPartial β I (Δ α) = 0) ∧
      variationalDeriv 1 2 1 (sourceForm Δ) = 0 ∧
      projSupport 1 2 2 (fun S ↦ jetOrderSet S = 1) (variationalDeriv 1 2 1 (sourceForm Δ)) = 0 ∧
      ((1 : ℝ) / 2) • ∑ α : Fin 2, ∑ β : Fin 2, ∑ I ∈ eqDegMultiIndices 1 1,
        (vertPartial β I (Δ α) + ((-1 : ℝ) ^ 1) • vertPartial α I (Δ β)) •
          (contactForm α 0 * contactForm β I) ≠ 0 := by
  intro e0 Δ
  have hdeg_e0 : MultiIndex.degree e0 = 1 := by simp [e0]
  have hord : ∀ (α β : Fin 2) (I : MultiIndex 1), 1 < MultiIndex.degree I →
      vertPartial β I (Δ α) = 0 := fun α β I hI ↦ by
    have hne : e0 ≠ I := fun h ↦ by rw [← h, hdeg_e0] at hI; omega
    fin_cases α <;> simp [Δ, vertPartial_jetCoord, hne]
  have hhe_neg : ∀ (α : Fin 2) (I : MultiIndex 1) (f : JetSmoothRing 1 2),
      higherEuler α I (-f) = -higherEuler α I f := fun α I f ↦ by
    rw [← neg_one_smul ℝ f, higherEuler_smul, neg_one_smul]
  have hvar : variationalDeriv 1 2 1 (sourceForm Δ) = 0 := by
    rw [variationalDeriv_sourceForm_eq_zero_iff_helmholtz Δ hord]
    intro α β I hI
    have hI01 : I = 0 ∨ I = e0 := by
      have h0 : I 0 ≤ 1 := by simpa [MultiIndex.degree_def] using hI
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h0 with hi | hi
      · left; ext j; fin_cases j; exact hi
      · right; ext j; fin_cases j; simp [e0, hi]
    rcases hI01 with rfl | rfl
    · fin_cases α <;> fin_cases β <;>
        simp [Δ, hhe_neg, vertPartial_jetCoord, higherEuler_jetCoord, show (e0 : MultiIndex 1) ≠ 0
          from fun h ↦ by have := congrArg MultiIndex.degree h; simp [e0] at this]
    · fin_cases α <;> fin_cases β <;>
        simp [Δ, hhe_neg, hdeg_e0, vertPartial_jetCoord, higherEuler_jetCoord]
  refine ⟨hord, hvar, by rw [hvar, map_zero], fun h0 ↦ ?_⟩
  have hlt : (⟨(0 : Fin 2), 0⟩ : ContactGen 1 2) < ⟨(1 : Fin 2), e0⟩ :=
    ContactGen.zero_lt_of_order_pos 0 (by simp [hdeg_e0])
  have hr := congrArg (fun ω : ContactAlgebra 1 2 ↦
    (contactAlgBasis 1 2).repr ω {⟨0, 0⟩, ⟨1, e0⟩}) h0
  rw [show (contactAlgBasis 1 2).repr (((1 : ℝ) / 2) • _) =
      ((1 : ℝ) / 2) • (contactAlgBasis 1 2).repr _ from
        LinearMap.map_smul_of_tower (contactAlgBasis 1 2).repr.toLinearMap _ _,
    map_zero, Finsupp.coe_smul, Pi.smul_apply, Finsupp.zero_apply,
    repr_sum_contactPair_eq (eqDegMultiIndices 1 1)
      (fun α β I ↦ vertPartial β I (Δ α) + ((-1 : ℝ) ^ 1) • vertPartial α I (Δ β))
      (mem_eqDegMultiIndices.mpr hdeg_e0) hlt] at hr
  have he0_ne : e0 ≠ 0 := fun h ↦ by have := congrArg MultiIndex.degree h; simp [e0] at this
  simp only [he0_ne, ↓reduceIte, sub_zero, pow_one, neg_one_smul, Δ, Matrix.cons_val_zero,
    Matrix.cons_val_one, map_neg, vertPartial_jetCoord, and_self, ↓reduceIte, neg_neg] at hr
  have h1 : (1 : JetSmoothRing 1 2) = 0 := by
    simp [← two_smul ℝ, smul_smul] at hr
  exact one_ne_zero h1

end NonDegenerateWitnesses

end Papers.arxiv_2512_24931
