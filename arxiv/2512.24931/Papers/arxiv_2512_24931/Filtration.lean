module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siye Wu, Haoran Yang, "On a new filtration
   of the variational bicomplex", arXiv:2512.24931, https://arxiv.org/abs/2512.24931. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See Papers/arxiv_2512_24931/README.md. -/

public import Papers.arxiv_2512_24931.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Filtration Properties, Graded Components, and $\bar{I}$ on $\mathrm{Gr}^l \Omega^{m,s}_0$
Formalization of Sections 2–3 of Siye Wu and Haoran Yang, *On a new filtration of the variational
bicomplex* (`arXiv:2512.24931v1`, `filt.tex:265–440`). -/

public section
namespace Papers.arxiv_2512_24931
open Manifold

/-! ### 1. Basic filtration properties and basis-support projections -/
section FiltrationProperties

private theorem basis_sum_repr {m q : ℕ} (ω : ContactAlgebra m q) :
    ∑ S ∈ ((contactAlgBasis m q).repr ω).support,
      (contactAlgBasis m q).repr ω S • contactAlgBasis m q S = ω := by
  simpa [Finsupp.linearCombination_apply, Finsupp.sum] using
    (contactAlgBasis m q).linearCombination_repr ω
private theorem mem_support_repr_sum {m q : ℕ} {ι : Type*} {s : Finset ι}
    {f : ι → ContactAlgebra m q} {T : Finset (ContactGen m q)}
    (hT : T ∈ ((contactAlgBasis m q).repr (∑ x ∈ s, f x)).support) :
    ∃ x ∈ s, T ∈ ((contactAlgBasis m q).repr (f x)).support := by
  rw [Finsupp.mem_support_iff, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply] at hT
  obtain ⟨x, hx, hfx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hT
  exact ⟨x, hx, Finsupp.mem_support_iff.mpr hfx⟩
private theorem mem_support_repr_smul {m q : ℕ} {R : Type*} [SMulZeroClass R (JetSmoothRing m q)]
    [SMulZeroClass R (ContactAlgebra m q)] [LinearMap.CompatibleSMul (ContactAlgebra m q)
      (Finset (ContactGen m q) →₀ JetSmoothRing m q) R (JetSmoothRing m q)]
    {c : R} {ω : ContactAlgebra m q} {T : Finset (ContactGen m q)}
    (hT : T ∈ ((contactAlgBasis m q).repr (c • ω)).support) :
    T ∈ ((contactAlgBasis m q).repr ω).support :=
  (LinearMapClass.map_smul_of_tower (contactAlgBasis m q).repr c ω ▸ hT) |> Finsupp.support_smul

theorem filtTopVertForm_mono (m q s : ℕ) : Monotone (filtTopVertForm m q s) :=
  fun _ _ hle _ hω ↦ mem_filtTopVertForm.mpr fun S hS ↦ (mem_filtTopVertForm.mp hω S hS).trans hle
theorem exists_mem_filtTopVertForm {m q s : ℕ} (ω : TopVertForm m q s) :
    ∃ l : ℕ, ω ∈ filtTopVertForm m q s l :=
  ⟨((contactAlgBasis m q).repr (ω : ContactAlgebra m q)).support.sup jetOrderSet,
    mem_filtTopVertForm.mpr fun _ hS ↦ Finset.le_sup (Finsupp.mem_support_iff.mpr hS)⟩
theorem filtTopVertForm_exhaustive (m q s : ℕ) : (⨆ l : ℕ, filtTopVertForm m q s l) = ⊤ :=
  eq_top_iff.mpr fun ω _ ↦
    let ⟨l, hl⟩ := exists_mem_filtTopVertForm ω; Submodule.mem_iSup_of_mem l hl
theorem filtTopVertFormZero_mono (m q s : ℕ) : Monotone (filtTopVertFormZero m q s) := by
  intro _ _ h; rw [filtTopVertFormZero_def, filtTopVertFormZero_def]
  exact inf_le_inf_left _ (filtTopVertForm_mono m q s h)
theorem exists_mem_filtTopVertFormZero {m q s : ℕ} {ω : TopVertForm m q s}
    (hω : ω ∈ topVertFormZero m q s) : ∃ l : ℕ, ω ∈ filtTopVertFormZero m q s l :=
  let ⟨l, hl⟩ := exists_mem_filtTopVertForm ω; ⟨l, mem_filtTopVertFormZero.mpr ⟨hω, hl⟩⟩
theorem filtTopVertFormZero_exhaustive (m q s : ℕ) :
    (⨆ l : ℕ, filtTopVertFormZero m q s l) = topVertFormZero m q s :=
  le_antisymm (iSup_le fun _ ↦ by rw [filtTopVertFormZero_def]; exact inf_le_left) fun _ hω ↦
    let ⟨l, hl⟩ := exists_mem_filtTopVertFormZero hω; Submodule.mem_iSup_of_mem l hl
theorem descFiltTopVertForm_anti (m q s : ℕ) : Antitone (descFiltTopVertForm m q s) := fun _ _ hle
    _ hω ↦ mem_descFiltTopVertForm.mpr fun S hS ↦ hle.trans (mem_descFiltTopVertForm.mp hω S hS)

private noncomputable def projSupportAlg (m q : ℕ) (P : Finset (ContactGen m q) → Prop)
    [DecidablePred P] : ContactAlgebra m q →ₗ[JetSmoothRing m q] ContactAlgebra m q :=
  (contactAlgBasis m q).constr (JetSmoothRing m q) fun S ↦ if P S then contactAlgBasis m q S else 0
private theorem repr_projSupportAlg (m q : ℕ) (P : Finset (ContactGen m q) → Prop)
    [DecidablePred P] (ω : ContactAlgebra m q) (T : Finset (ContactGen m q)) :
    (contactAlgBasis m q).repr (projSupportAlg m q P ω) T =
      if P T then (contactAlgBasis m q).repr ω T else 0 := by
  conv_lhs => rw [← basis_sum_repr ω]; simp only [map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  rw [Finset.sum_eq_single T (fun S _ hST ↦ by
      rw [map_smul, projSupportAlg, Module.Basis.constr_basis]; split_ifs <;> simp [hST])
    fun hT ↦ by simp [Finsupp.notMem_support_iff.mp hT]]
  rw [map_smul, projSupportAlg, Module.Basis.constr_basis]; split_ifs <;> simp

/-- $\mathcal{R}^\infty$-linear projection on `TopVertForm m q s` retaining basis components
satisfying `P`. -/
noncomputable def projSupport (m q s : ℕ) (P : Finset (ContactGen m q) → Prop)
    [DecidablePred P] : TopVertForm m q s →ₗ[JetSmoothRing m q] TopVertForm m q s where
  toFun ω := ⟨projSupportAlg m q P (ω : ContactAlgebra m q), by
    rw [mem_exteriorPower_iff_repr_eq_zero]; intro S hS; rw [repr_projSupportAlg,
      (mem_exteriorPower_iff_repr_eq_zero _).mp ω.2 S hS, ite_self]⟩
  map_add' _ _ := Subtype.ext (by simp)
  map_smul' _ _ := Subtype.ext (by simp)
@[simp] theorem repr_projSupport (m q s : ℕ) (P : Finset (ContactGen m q) → Prop)
    [DecidablePred P] (ω : TopVertForm m q s) (S : Finset (ContactGen m q)) :
    (contactAlgBasis m q).repr (projSupport m q s P ω : ContactAlgebra m q) S =
      if P S then (contactAlgBasis m q).repr (ω : ContactAlgebra m q) S else 0 :=
  repr_projSupportAlg m q P (ω : ContactAlgebra m q) S
theorem projSupport_mem_topVertFormBySupport (m q s : ℕ) (P : Finset (ContactGen m q) → Prop)
    [DecidablePred P] (ω : TopVertForm m q s) :
    projSupport m q s P ω ∈ topVertFormBySupport m q s P := by
  rw [mem_topVertFormBySupport]; intro S hS; rw [repr_projSupport] at hS
  by_contra hP; simp [hP] at hS
theorem projSupport_mem_topVertFormBySupport_of_mem {m q s : ℕ}
    {P Q : Finset (ContactGen m q) → Prop} [DecidablePred P] {ω : TopVertForm m q s}
    (hω : ω ∈ topVertFormBySupport m q s Q) :
    projSupport m q s P ω ∈ topVertFormBySupport m q s Q := by
  rw [mem_topVertFormBySupport] at hω ⊢; intro S hS; rw [repr_projSupport] at hS
  split_ifs at hS <;> [exact hω S hS; exact absurd rfl hS]
theorem projSupport_eq_self_of_mem {m q s : ℕ} {P : Finset (ContactGen m q) → Prop}
    [DecidablePred P] {ω : TopVertForm m q s} (hω : ω ∈ topVertFormBySupport m q s P) :
    projSupport m q s P ω = ω := by
  rw [mem_topVertFormBySupport] at hω; ext1; apply (contactAlgBasis m q).repr.injective; ext S
  rw [repr_projSupport]; split_ifs with hP <;> [rfl; exact by_contra fun h ↦ hP (hω S (Ne.symm h))]
theorem projSupport_eq_zero_of_disjoint {m q s : ℕ} {P Q : Finset (ContactGen m q) → Prop}
    [DecidablePred P] (hPQ : ∀ S, Q S → ¬ P S) {ω : TopVertForm m q s}
    (hω : ω ∈ topVertFormBySupport m q s Q) : projSupport m q s P ω = 0 := by
  rw [mem_topVertFormBySupport] at hω; ext1; apply (contactAlgBasis m q).repr.injective; ext S
  rw [repr_projSupport, ZeroMemClass.coe_zero, map_zero, Finsupp.zero_apply]
  split_ifs with hP <;> [exact by_contra fun hne ↦ hPQ S (hω S hne) hP; rfl]
private theorem projSupport_add_split (m q s : ℕ) (P Q R : Finset (ContactGen m q) → Prop)
    [DecidablePred Q] [DecidablePred R] (hdisj : ∀ S, P S → ¬ (Q S ∧ R S))
    (hcov : ∀ S, P S → Q S ∨ R S) {ω : TopVertForm m q s}
    (hω : ω ∈ topVertFormBySupport m q s P) :
    projSupport m q s Q ω + projSupport m q s R ω = ω := by
  rw [mem_topVertFormBySupport] at hω; ext1; apply (contactAlgBasis m q).repr.injective; ext S
  rw [Submodule.coe_add, map_add, Finsupp.add_apply, repr_projSupport, repr_projSupport]
  by_cases hPS : P S
  · rcases hcov S hPS with hQ | hR <;>
      [simp [hQ, show ¬R S from fun h ↦ hdisj S hPS ⟨hQ, h⟩];
       simp [hR, show ¬Q S from fun h ↦ hdisj S hPS ⟨h, hR⟩]]
  · simp [by_contra fun hne ↦ hPS (hω S hne)]
theorem projSupport_add_compl (m q s : ℕ) (P : Finset (ContactGen m q) → Prop)
    [DecidablePred P] (ω : TopVertForm m q s) :
    projSupport m q s P ω + projSupport m q s (fun S ↦ ¬ P S) ω = ω :=
  projSupport_add_split m q s (fun _ ↦ True) P (fun S ↦ ¬ P S) (fun _ _ h ↦ h.2 h.1)
    (fun S _ ↦ em (P S)) (mem_topVertFormBySupport.mpr fun _ _ ↦ trivial)
end FiltrationProperties

/-! ### 2. Span characterizations of the filtered submodules -/
section SpanCharacterizations

private noncomputable def basisTopVert {m q s : ℕ} (S : Finset (ContactGen m q))
    (h : S.card = s) : TopVertForm m q s :=
  ⟨contactAlgBasis m q S, h ▸ contactAlgBasis_mem_exteriorPower S⟩
private theorem list_prod_contactForm_eq_zero_or_basis {m q : ℕ} :
    ∀ (s : ℕ) (α : Fin s → Fin q) (I : Fin s → MultiIndex m),
      ((List.ofFn fun k : Fin s ↦ contactForm (m := m) (q := q) (α k) (I k)).prod = 0) ∨
        ∃ (ε : ℤˣ) (S : Finset (ContactGen m q)), S.card = s ∧
          S.sum ContactGen.order = ∑ k : Fin s, MultiIndex.degree (I k) ∧
          (∀ g ∈ S, ∃ k : Fin s, g = ⟨α k, I k⟩) ∧ (∀ k : Fin s, ⟨α k, I k⟩ ∈ S) ∧
          (List.ofFn fun k : Fin s ↦ contactForm (m := m) (q := q) (α k) (I k)).prod =
            ε • contactAlgBasis m q S
  | 0, _, _ => Or.inr ⟨1, ∅, rfl, rfl, fun _ h ↦ by simp at h, fun k ↦ Fin.elim0 k, by simp⟩
  | s + 1, α, I => by
    rw [List.ofFn_succ, List.prod_cons]
    rcases list_prod_contactForm_eq_zero_or_basis s (fun k ↦ α k.succ) (fun k ↦ I k.succ) with
        h0 | ⟨ε, S, hcard, hord, hmem1, hmem2, hprod⟩
    · exact Or.inl (by rw [h0, mul_zero])
    · rw [hprod, mul_smul_comm]; let g₀ : ContactGen m q := ⟨α 0, I 0⟩
      change ε • (contactForm g₀.fiber g₀.jet * contactAlgBasis m q S) = 0 ∨ _
      rw [contactForm_mul_basis]; split_ifs with hg₀
      · exact Or.inl (by simp)
      · exact Or.inr ⟨ε * TauCeti.ExteriorAlgebra.basisEraseSign g₀ (insert g₀ S), insert g₀ S,
          by rw [Finset.card_insert_of_notMem hg₀, hcard],
          by rw [Finset.sum_insert hg₀, hord, Fin.sum_univ_succ]; rfl,
          fun g hg ↦ (Finset.mem_insert.mp hg).elim (fun h ↦ ⟨0, h⟩)
            (fun hgS ↦ let ⟨k, hk⟩ := hmem1 g hgS; ⟨k.succ, hk⟩),
          Fin.cases (Finset.mem_insert_self g₀ S) fun j ↦ Finset.mem_insert_of_mem (hmem2 j),
          by rw [mul_smul]⟩
private theorem basis_eq_list_prod_contactForm {m q s : ℕ} {S : Finset (ContactGen m q)}
    (hS : S.card = s) : ∃ (α : Fin s → Fin q) (I : Fin s → MultiIndex m),
      (∀ k, ⟨α k, I k⟩ ∈ S) ∧ (∀ g ∈ S, ∃ k, g = ⟨α k, I k⟩) ∧
      (∑ k : Fin s, MultiIndex.degree (I k) = jetOrderSet S) ∧ contactAlgBasis m q S =
        (List.ofFn fun k : Fin s ↦ contactForm (m := m) (q := q) (α k) (I k)).prod := by
  let l := S.sort (· ≤ ·); have hlen : l.length = s := by rw [Finset.length_sort, hS]
  let α : Fin s → Fin q := fun k ↦ (l[k.val]'(hlen ▸ k.isLt)).fiber
  let I : Fin s → MultiIndex m := fun k ↦ (l[k.val]'(hlen ▸ k.isLt)).jet
  refine ⟨α, I, fun k ↦ (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem (hlen ▸ k.isLt)),
    fun g hg ↦ let ⟨i, hi, hgi⟩ := List.mem_iff_getElem.mp ((Finset.mem_sort (· ≤ ·)).mpr hg)
      ⟨⟨i, hlen ▸ hi⟩, hgi.symm⟩, ?_, ?_⟩
  · rw [jetOrderSet_def, ← Finset.sort_toFinset S (· ≤ ·), List.sum_toFinset _
      (Finset.sort_nodup S (· ≤ ·)), show l.map ContactGen.order = List.ofFn fun k : Fin s ↦
      MultiIndex.degree (I k) from List.ext_getElem (by simp [hlen]) fun i _ _ ↦ by
      simp only [List.getElem_map, List.getElem_ofFn]; exact ContactGen.order_mk _ _,
      List.sum_ofFn]
  · rw [contactAlgBasis_def, Module.Basis.exteriorAlgebra_eq_prod_map_sort, List.map_map,
      show l.map ((ExteriorAlgebra.ι (JetSmoothRing m q)) ∘ (contactOneFormBasis m q)) =
        List.ofFn fun k : Fin s ↦ contactForm (m := m) (q := q) (α k) (I k) from
      List.ext_getElem (by simp [hlen]) fun i _ _ ↦ by
        simp [α, I, contactForm_def, contactOneFormBasis_apply]]
private theorem topVertFormBySupport_eq_span_listProd (m q s : ℕ)
    (P : Finset (ContactGen m q) → Prop) (R : (Fin s → Fin q) → (Fin s → MultiIndex m) → Prop)
    (hPR : ∀ S : Finset (ContactGen m q), S.card = s → P S → ∀ α I, (∀ k, ⟨α k, I k⟩ ∈ S) →
      (∀ g ∈ S, ∃ k, g = ⟨α k, I k⟩) → ∑ k : Fin s, MultiIndex.degree (I k) = jetOrderSet S → R α I)
    (hRP : ∀ α I, R α I → ∀ S : Finset (ContactGen m q), S.card = s →
      (∀ g ∈ S, ∃ k, g = ⟨α k, I k⟩) → (∀ k, ⟨α k, I k⟩ ∈ S) →
        S.sum ContactGen.order = ∑ k : Fin s, MultiIndex.degree (I k) → P S) :
    topVertFormBySupport m q s P = Submodule.span (JetSmoothRing m q)
      {ω : TopVertForm m q s | ∃ (α : Fin s → Fin q) (I : Fin s → MultiIndex m), R α I ∧
        (ω : ContactAlgebra m q) =
          (List.ofFn fun k : Fin s ↦ contactForm (m := m) (q := q) (α k) (I k)).prod} := by
  apply le_antisymm
  · intro ω hω; rw [mem_topVertFormBySupport] at hω
    have hmem : ∀ S ∈ ((contactAlgBasis m q).repr (ω : ContactAlgebra m q)).support,
        S.card = s ∧ P S := fun S hS ↦ ⟨by_contra fun hne ↦ (Finsupp.mem_support_iff.mp hS)
      ((mem_exteriorPower_iff_repr_eq_zero (ω : ContactAlgebra m q)).mp ω.2 S hne),
      hω S (Finsupp.mem_support_iff.mp hS)⟩
    rw [show ω = ∑ S ∈ ((contactAlgBasis m q).repr (ω : ContactAlgebra m q)).support.attach,
        (contactAlgBasis m q).repr (ω : ContactAlgebra m q) S.1 •
          basisTopVert S.1 (hmem S.1 S.2).1 by
      ext1; rw [Submodule.coe_sum]; conv_lhs => rw [← basis_sum_repr (ω : ContactAlgebra m q)]
      exact (Finset.sum_attach _ fun S ↦
        (contactAlgBasis m q).repr (ω : ContactAlgebra m q) S • contactAlgBasis m q S).symm]
    refine Submodule.sum_mem _ fun S _ ↦ Submodule.smul_mem _ _ ?_
    obtain ⟨α, I, hk, hg, hsum, hprod⟩ := basis_eq_list_prod_contactForm (hmem S.1 S.2).1
    exact Submodule.subset_span
      ⟨α, I, hPR S.1 (hmem S.1 S.2).1 (hmem S.1 S.2).2 α I hk hg hsum, hprod⟩
  · rw [Submodule.span_le]; rintro ω ⟨α, I, hR, hcoe⟩
    rcases list_prod_contactForm_eq_zero_or_basis s α I with h0 | ⟨_, S, hcard, hsum, hg, hk, hprod⟩
    · exact (Subtype.ext (hcoe.trans h0) : ω = 0) ▸ zero_mem _
    · rw [SetLike.mem_coe, mem_topVertFormBySupport]; intro T hT
      rw [hcoe, hprod, map_zsmul_unit, Units.smul_def, Module.Basis.repr_self] at hT
      obtain rfl : T = S := by_contra fun hne ↦ hT (by simp [hne])
      exact hRP α I hR T hcard hg hk hsum
private theorem filtTopVertForm_eq_bySupport (m q s l : ℕ) : filtTopVertForm m q s l =
    topVertFormBySupport m q s (fun S ↦ jetOrderSet S ≤ l) := by ext; simp
private theorem prevFiltTopVertForm_eq_bySupport (m q s l : ℕ) : prevFiltTopVertForm m q s l =
    topVertFormBySupport m q s (fun S ↦ jetOrderSet S < l) := by ext; simp
private theorem homogTopVertForm_eq_bySupport (m q s l : ℕ) : homogTopVertForm m q s l =
    topVertFormBySupport m q s (fun S ↦ jetOrderSet S = l) := by ext; simp
private theorem descFiltTopVertForm_eq_bySupport (m q s l : ℕ) : descFiltTopVertForm m q s l =
    topVertFormBySupport m q s (fun S ↦ l ≤ jetOrderSet S) := by ext; simp
private theorem topVertFormZero_eq_bySupport (m q s : ℕ) :
    topVertFormZero m q s = topVertFormBySupport m q s HasZeroOrderGen := by ext; simp
theorem filtTopVertForm_eq_span (m q s l : ℕ) : filtTopVertForm m q s l =
    Submodule.span (JetSmoothRing m q) {ω : TopVertForm m q s | ∃ (α : Fin s → Fin q)
      (I : Fin s → MultiIndex m), ∑ k : Fin s, MultiIndex.degree (I k) ≤ l ∧
        (ω : ContactAlgebra m q) =
          (List.ofFn fun k : Fin s ↦ contactForm (m := m) (q := q) (α k) (I k)).prod} :=
  (filtTopVertForm_eq_bySupport m q s l).trans <| topVertFormBySupport_eq_span_listProd m q s _ _
    (fun _ _ ho _ _ _ _ hs ↦ hs.symm ▸ ho)
    (fun _ _ hR _ _ _ _ hs ↦ jetOrderSet_def _ ▸ hs.symm ▸ hR)
theorem descFiltTopVertForm_eq_span (m q s l : ℕ) : descFiltTopVertForm m q s l =
    Submodule.span (JetSmoothRing m q) {ω : TopVertForm m q s | ∃ (α : Fin s → Fin q)
      (I : Fin s → MultiIndex m), l ≤ ∑ k : Fin s, MultiIndex.degree (I k) ∧
        (ω : ContactAlgebra m q) =
          (List.ofFn fun k : Fin s ↦ contactForm (m := m) (q := q) (α k) (I k)).prod} :=
  (descFiltTopVertForm_eq_bySupport m q s l).trans <|
    topVertFormBySupport_eq_span_listProd m q s _ _ (fun _ _ ho _ _ _ _ hs ↦ hs.symm ▸ ho)
      (fun _ _ hR _ _ _ _ hs ↦ jetOrderSet_def _ ▸ hs.symm ▸ hR)
theorem topVertFormZero_eq_span (m q s : ℕ) : topVertFormZero m q s =
    Submodule.span (JetSmoothRing m q) {ω : TopVertForm m q s | ∃ (α : Fin s → Fin q)
      (I : Fin s → MultiIndex m), (∃ k : Fin s, I k = 0) ∧ (ω : ContactAlgebra m q) =
        (List.ofFn fun k : Fin s ↦ contactForm (m := m) (q := q) (α k) (I k)).prod} :=
  (topVertFormZero_eq_bySupport m q s).trans <| topVertFormBySupport_eq_span_listProd m q s _ _
    (fun S _ hz _ _ _ hg _ ↦ let ⟨g, hgS, hg0⟩ := (hasZeroOrderGen_iff S).mp hz
      let ⟨k, hk⟩ := hg g hgS; ⟨k, (congrArg ContactGen.jet hk).symm.trans hg0⟩)
    (fun α I ⟨k, hk0⟩ S _ _ hk _ ↦ (hasZeroOrderGen_iff S).mpr ⟨⟨α k, I k⟩, hk k, hk0⟩)
theorem filtTopVertFormZero_eq_span (m q s l : ℕ) : filtTopVertFormZero m q s l =
    Submodule.span (JetSmoothRing m q) {ω : TopVertForm m q s | ∃ (α : Fin s → Fin q)
      (I : Fin s → MultiIndex m), (∃ k : Fin s, I k = 0) ∧
        ∑ k : Fin s, MultiIndex.degree (I k) ≤ l ∧ (ω : ContactAlgebra m q) =
          (List.ofFn fun k : Fin s ↦ contactForm (m := m) (q := q) (α k) (I k)).prod} := by
  rw [show filtTopVertFormZero m q s l = topVertFormBySupport m q s
    (fun S ↦ HasZeroOrderGen S ∧ jetOrderSet S ≤ l) from by ext; simp [forall_and]]
  simpa only [and_assoc] using topVertFormBySupport_eq_span_listProd m q s
    (fun S ↦ HasZeroOrderGen S ∧ jetOrderSet S ≤ l)
    (fun α I ↦ (∃ k : Fin s, I k = 0) ∧ ∑ k : Fin s, MultiIndex.degree (I k) ≤ l)
    (fun S _ ⟨hz, ho⟩ _ _ _ hg hs ↦ let ⟨g, hgS, hg0⟩ := (hasZeroOrderGen_iff S).mp hz
      let ⟨k, hk⟩ := hg g hgS; ⟨⟨k, (congrArg ContactGen.jet hk).symm.trans hg0⟩, hs.symm ▸ ho⟩)
    (fun α I ⟨⟨k, hk0⟩, ho⟩ S _ _ hk hs ↦
      ⟨(hasZeroOrderGen_iff S).mpr ⟨⟨α k, I k⟩, hk k, hk0⟩, by rw [jetOrderSet_def, hs]; exact ho⟩)
end SpanCharacterizations

/-! ### 3. Graded identifications and direct-sum splittings -/
section GradedAndSplittings
private theorem projSupport_homog_eq_zero_iff {m q s l : ℕ} {ω : TopVertForm m q s} :
    projSupport m q s (fun S ↦ jetOrderSet S = l) ω = 0 ↔
      ∀ S, (contactAlgBasis m q).repr (ω : ContactAlgebra m q) S ≠ 0 → jetOrderSet S ≠ l := by
  rw [← Subtype.coe_inj, ZeroMemClass.coe_zero, ← (contactAlgBasis m q).repr.injective.eq_iff,
    map_zero, Finsupp.ext_iff]; simp [repr_projSupport, ne_eq, not_imp_comm]
private noncomputable def supportEquivHomog {m q s : ℕ} (l : ℕ)
    (F P H : Submodule (JetSmoothRing m q) (TopVertForm m q s)) (hHF : H ≤ F)
    (hHh : H ≤ homogTopVertForm m q s l)
    (hH : ∀ ω : F, projSupport m q s (fun S ↦ jetOrderSet S = l) ω.1 ∈ H)
    (hker : ∀ ω : F, projSupport m q s (fun S ↦ jetOrderSet S = l) ω.1 = 0 ↔ ω.1 ∈ P) :
    (F ⧸ P.comap F.subtype) ≃ₗ[JetSmoothRing m q] H :=
  let proj : F →ₗ[JetSmoothRing m q] H := ⟨⟨fun ω ↦ ⟨projSupport m q s (fun S ↦ jetOrderSet S = l)
    ω.1, hH ω⟩, fun _ _ ↦ Subtype.ext (map_add _ _ _)⟩, fun _ _ ↦ Subtype.ext (map_smul _ _ _)⟩
  let hle : P.comap F.subtype ≤ LinearMap.ker proj := fun ω hω ↦ Subtype.ext ((hker ω).mpr hω)
  have hsec : ∀ η : H, proj ⟨η.1, hHF η.2⟩ = η := fun η ↦ Subtype.ext
    (projSupport_eq_self_of_mem ((homogTopVertForm_eq_bySupport m q s l) ▸ hHh η.2))
  LinearEquiv.ofLinearMap (Submodule.liftQ (P.comap F.subtype) proj hle)
    ((Submodule.mkQ (P.comap F.subtype)).comp (Submodule.inclusion hHF)) (LinearMap.ext hsec)
    (Submodule.linearMap_qext _ <| LinearMap.ext fun ω ↦ by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, Submodule.mkQ_apply,
        Submodule.inclusion_apply]
      rw [Submodule.Quotient.eq, Submodule.mem_comap, Submodule.subtype_apply, Submodule.coe_sub,
        Submodule.liftQ_apply, ← hker ⟨(proj ω).1 - ω.1, sub_mem (hHF (proj ω).2) ω.2⟩, map_sub,
        show projSupport m q s (fun S ↦ jetOrderSet S = l) (proj ω).1 = (proj ω).1 from
          congrArg Subtype.val (hsec (proj ω)),
        show (proj ω).1 = projSupport m q s _ ω.1 from rfl, sub_self])
private theorem supportEquivHomog_mk {m q s l : ℕ}
    {F P H : Submodule (JetSmoothRing m q) (TopVertForm m q s)} {hHF hHh hH hker} (ω : F) :
    (supportEquivHomog l F P H hHF hHh hH hker (Submodule.Quotient.mk ω) : TopVertForm m q s) =
      projSupport m q s (fun S ↦ jetOrderSet S = l) ω.1 := by
  simp only [supportEquivHomog, LinearEquiv.coe_ofLinearMap]
  exact congrArg Subtype.val (Submodule.liftQ_apply _ _ _)
private theorem supportEquivHomog_symm {m q s l : ℕ}
    {F P H : Submodule (JetSmoothRing m q) (TopVertForm m q s)} {hHF hHh hH hker} (η : H) :
    (supportEquivHomog l F P H hHF hHh hH hker).symm η = Submodule.Quotient.mk ⟨η.1, hHF η.2⟩ := by
  rw [LinearEquiv.symm_apply_eq]; apply Subtype.ext; rw [supportEquivHomog_mk]
  exact (projSupport_eq_self_of_mem ((homogTopVertForm_eq_bySupport m q s l) ▸ hHh η.2)).symm
private theorem mem_filtZero_of_homogZero {m q s l : ℕ} {ω : TopVertForm m q s}
    (hω : ω ∈ homogTopVertFormZero m q s l) : ω ∈ filtTopVertFormZero m q s l :=
  mem_filtTopVertFormZero.mpr ⟨(mem_homogTopVertFormZero.mp hω).1, mem_filtTopVertForm.mpr
    fun S hS ↦ (mem_homogTopVertForm.mp (mem_homogTopVertFormZero.mp hω).2 S hS).le⟩
private theorem projSupport_mem_zero_of_filtZero {m q s l : ℕ} {P : Finset (ContactGen m q) → Prop}
    [DecidablePred P] (ω : filtTopVertFormZero m q s l) :
    projSupport m q s P ω.1 ∈ topVertFormZero m q s :=
  (topVertFormZero_eq_bySupport m q s).symm ▸ projSupport_mem_topVertFormBySupport_of_mem
    ((topVertFormZero_eq_bySupport m q s) ▸ (mem_filtTopVertFormZero.mp ω.2).1)

/-- Graded isomorphism $\mathrm{Gr}^l \Omega^{m,s} \cong \Omega^{m,s}_{\mathrm{homog}, l}$. -/
noncomputable def grTopVertFormEquivHomog (m q s l : ℕ) :
    GrTopVertForm m q s l ≃ₗ[JetSmoothRing m q] homogTopVertForm m q s l :=
  supportEquivHomog l (filtTopVertForm m q s l) (prevFiltTopVertForm m q s l)
    (homogTopVertForm m q s l)
    (fun _ hω ↦ mem_filtTopVertForm.mpr fun S hS ↦ (mem_homogTopVertForm.mp hω S hS).le) le_rfl
    (fun ω ↦ (homogTopVertForm_eq_bySupport m q s l).symm ▸
      projSupport_mem_topVertFormBySupport m q s _ ω.1)
    fun ω ↦ by rw [projSupport_homog_eq_zero_iff, mem_prevFiltTopVertForm]; exact ⟨fun h S hS ↦
      lt_of_le_of_ne (mem_filtTopVertForm.mp ω.2 S hS) (h S hS), fun h S hS ↦ ne_of_lt (h S hS)⟩
@[simp] theorem grTopVertFormEquivHomog_mk (m q s l : ℕ) (ω : filtTopVertForm m q s l) :
    (grTopVertFormEquivHomog m q s l (Submodule.Quotient.mk ω) : TopVertForm m q s) =
      projSupport m q s (fun S ↦ jetOrderSet S = l) ω.1 := supportEquivHomog_mk ω
@[simp] theorem grTopVertFormEquivHomog_symm_apply (m q s l : ℕ) (η : homogTopVertForm m q s l) :
    (grTopVertFormEquivHomog m q s l).symm η = Submodule.Quotient.mk ⟨η.1,
      mem_filtTopVertForm.mpr fun S hS ↦ (mem_homogTopVertForm.mp η.2 S hS).le⟩ :=
  supportEquivHomog_symm η

/-- Associated graded module ${}'\mathrm{Gr}^l \Omega^{m,s}
= {}'F^l \Omega^{m,s} / {}'F^{l+1} \Omega^{m,s}$ of the opposite descending filtration. -/
abbrev DescGrTopVertForm (m q s l : ℕ) : Type := (descFiltTopVertForm m q s l) ⧸
  (descFiltTopVertForm m q s (l + 1)).comap (descFiltTopVertForm m q s l).subtype
/-- Graded isomorphism ${}'\mathrm{Gr}^l \Omega^{m,s} \cong \Omega^{m,s}_{\mathrm{homog}, l}$
(`filt.tex:298`). -/
noncomputable def descGrTopVertFormEquivHomog (m q s l : ℕ) :
    DescGrTopVertForm m q s l ≃ₗ[JetSmoothRing m q] homogTopVertForm m q s l :=
  supportEquivHomog l (descFiltTopVertForm m q s l) (descFiltTopVertForm m q s (l + 1))
    (homogTopVertForm m q s l)
    (fun _ hω ↦ mem_descFiltTopVertForm.mpr fun S hS ↦ (mem_homogTopVertForm.mp hω S hS).ge) le_rfl
    (fun ω ↦ (homogTopVertForm_eq_bySupport m q s l).symm ▸
      projSupport_mem_topVertFormBySupport m q s _ ω.1)
    fun ω ↦ by rw [projSupport_homog_eq_zero_iff, mem_descFiltTopVertForm]; exact ⟨fun h S hS ↦
      by have := mem_descFiltTopVertForm.mp ω.2 S hS; have := h S hS; omega,
      fun h S hS ↦ by have := h S hS; omega⟩
@[simp] theorem descGrTopVertFormEquivHomog_mk (m q s l : ℕ) (ω : descFiltTopVertForm m q s l) :
    (descGrTopVertFormEquivHomog m q s l (Submodule.Quotient.mk ω) : TopVertForm m q s) =
      projSupport m q s (fun S ↦ jetOrderSet S = l) ω.1 := supportEquivHomog_mk ω
@[simp] theorem descGrTopVertFormEquivHomog_symm_apply (m q s l : ℕ)
    (η : homogTopVertForm m q s l) :
    (descGrTopVertFormEquivHomog m q s l).symm η = Submodule.Quotient.mk ⟨η.1,
      mem_descFiltTopVertForm.mpr fun S hS ↦ (mem_homogTopVertForm.mp η.2 S hS).ge⟩ :=
  supportEquivHomog_symm η

/-- Graded isomorphism $\mathrm{Gr}^l \Omega^{m,s}_0 \cong (\Omega^{m,s}_0)_{\mathrm{homog}, l}$. -/
noncomputable def grTopVertFormZeroEquivHomog (m q s l : ℕ) :
    GrTopVertFormZero m q s l ≃ₗ[JetSmoothRing m q] homogTopVertFormZero m q s l :=
  supportEquivHomog l (filtTopVertFormZero m q s l) (prevFiltTopVertFormZero m q s l)
    (homogTopVertFormZero m q s l) (fun _ ↦ mem_filtZero_of_homogZero)
    (fun _ h ↦ (mem_homogTopVertFormZero.mp h).2)
    (fun ω ↦ mem_homogTopVertFormZero.mpr ⟨projSupport_mem_zero_of_filtZero ω,
      (homogTopVertForm_eq_bySupport m q s l).symm ▸
        projSupport_mem_topVertFormBySupport m q s _ ω.1⟩)
    fun ω ↦ by rw [projSupport_homog_eq_zero_iff, mem_prevFiltTopVertFormZero,
      mem_prevFiltTopVertForm]; exact ⟨fun h ↦ ⟨(mem_filtTopVertFormZero.mp ω.2).1, fun S hS ↦
        lt_of_le_of_ne (mem_filtTopVertForm.mp (mem_filtTopVertFormZero.mp ω.2).2 S hS) (h S hS)⟩,
      fun h S hS ↦ ne_of_lt (h.2 S hS)⟩
@[simp] theorem grTopVertFormZeroEquivHomog_mk (m q s l : ℕ) (ω : filtTopVertFormZero m q s l) :
    (grTopVertFormZeroEquivHomog m q s l (Submodule.Quotient.mk ω) : TopVertForm m q s) =
      projSupport m q s (fun S ↦ jetOrderSet S = l) ω.1 := supportEquivHomog_mk ω
@[simp] theorem grTopVertFormZeroEquivHomog_symm_apply (m q s l : ℕ)
    (η : homogTopVertFormZero m q s l) : (grTopVertFormZeroEquivHomog m q s l).symm η =
      Submodule.Quotient.mk ⟨η.1, mem_filtTopVertFormZero.mpr
        ⟨(mem_homogTopVertFormZero.mp η.2).1, mem_filtTopVertForm.mpr fun S hS ↦
          (mem_homogTopVertForm.mp (mem_homogTopVertFormZero.mp η.2).2 S hS).le⟩⟩ :=
  supportEquivHomog_symm η
private theorem projSupport_lt_add_homog {m q s l : ℕ}
    (x : prevFiltTopVertFormZero m q s l) (y : homogTopVertFormZero m q s l) :
    projSupport m q s (fun S ↦ jetOrderSet S < l) (x.1 + y.1) = x.1 ∧
      projSupport m q s (fun S ↦ jetOrderSet S = l) (x.1 + y.1) = y.1 :=
  let hx := (prevFiltTopVertForm_eq_bySupport m q s l) ▸ (mem_prevFiltTopVertFormZero.mp x.2).2
  let hy := (homogTopVertForm_eq_bySupport m q s l) ▸ (mem_homogTopVertFormZero.mp y.2).2
  ⟨by rw [map_add, projSupport_eq_self_of_mem hx, projSupport_eq_zero_of_disjoint
      (Q := fun S ↦ jetOrderSet S = l) (fun _ h ↦ by omega) hy, add_zero],
    by rw [map_add, projSupport_eq_zero_of_disjoint (Q := fun S ↦ jetOrderSet S < l)
      (fun _ h ↦ by omega) hx, projSupport_eq_self_of_mem hy, zero_add]⟩
/-- Direct-sum splitting $F^l \Omega^{m,s}_0 \cong F^{l-1}\Omega^{m,s}_0 \times
(\Omega^{m,s}_0)_{\mathrm{homog}, l}$. -/
noncomputable def filtTopVertFormZeroSplitEquiv (m q s l : ℕ) : filtTopVertFormZero m q s l ≃ₗ[
    JetSmoothRing m q] prevFiltTopVertFormZero m q s l × homogTopVertFormZero m q s l :=
  LinearEquiv.ofLinearMap
    ⟨⟨fun ω ↦ (⟨projSupport m q s (fun S ↦ jetOrderSet S < l) ω.1, mem_prevFiltTopVertFormZero.mpr
        ⟨projSupport_mem_zero_of_filtZero ω, (prevFiltTopVertForm_eq_bySupport m q s l).symm ▸
          projSupport_mem_topVertFormBySupport m q s _ ω.1⟩⟩,
       ⟨projSupport m q s (fun S ↦ jetOrderSet S = l) ω.1, mem_homogTopVertFormZero.mpr
        ⟨projSupport_mem_zero_of_filtZero ω, (homogTopVertForm_eq_bySupport m q s l).symm ▸
          projSupport_mem_topVertFormBySupport m q s _ ω.1⟩⟩),
      fun _ _ ↦ Prod.ext (Subtype.ext (map_add _ _ _)) (Subtype.ext (map_add _ _ _))⟩,
      fun _ _ ↦ Prod.ext (Subtype.ext (map_smul _ _ _)) (Subtype.ext (map_smul _ _ _))⟩
    ⟨⟨fun p ↦ ⟨p.1.1 + p.2.1, add_mem (prevFiltTopVertFormZero_le_filtTopVertFormZero m q s l p.1.2)
        (mem_filtZero_of_homogZero p.2.2)⟩,
      fun _ _ ↦ Subtype.ext (by simp; abel)⟩, fun _ _ ↦ Subtype.ext (by simp)⟩
    (LinearMap.ext fun ⟨x, y⟩ ↦ Prod.ext (Subtype.ext (projSupport_lt_add_homog x y).1)
      (Subtype.ext (projSupport_lt_add_homog x y).2))
    (LinearMap.ext fun ω ↦ Subtype.ext <| projSupport_add_split m q s (fun S ↦ jetOrderSet S ≤ l)
      (fun S ↦ jetOrderSet S < l) (fun S ↦ jetOrderSet S = l) (fun _ _ h ↦ absurd h.2 h.1.ne)
      (fun _ h ↦ lt_or_eq_of_le h) ((filtTopVertForm_eq_bySupport m q s l) ▸
        (mem_filtTopVertFormZero.mp ω.2).2))
/-- $\mathcal{R}^\infty$-linear splitting $F^l \Omega^{m,s}_0 \cong F^{l-1} \Omega^{m,s}_0 \times
\mathrm{Gr}^l \Omega^{m,s}_0$ used in the block-matrix representation of $I_l$. -/
noncomputable def filtTopVertFormZeroSplitGrEquiv (m q s l : ℕ) : filtTopVertFormZero m q s l ≃ₗ[
    JetSmoothRing m q] prevFiltTopVertFormZero m q s l × GrTopVertFormZero m q s l :=
  (filtTopVertFormZeroSplitEquiv m q s l).trans ((LinearEquiv.refl (JetSmoothRing m q)
    (prevFiltTopVertFormZero m q s l)).prodCongr (grTopVertFormZeroEquivHomog m q s l).symm)
@[simp] theorem filtTopVertFormZeroSplitGrEquiv_fst (m q s l : ℕ)
    (ω : filtTopVertFormZero m q s l) : ((filtTopVertFormZeroSplitGrEquiv m q s l ω).1 :
      TopVertForm m q s) = projSupport m q s (fun S ↦ jetOrderSet S < l) ω.1 := by
  simp only [filtTopVertFormZeroSplitGrEquiv, filtTopVertFormZeroSplitEquiv,
    LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply, LinearEquiv.refl_apply,
    LinearEquiv.coe_ofLinearMap, LinearMap.coe_mk, AddHom.coe_mk]
@[simp] theorem filtTopVertFormZeroSplitGrEquiv_snd (m q s l : ℕ)
    (ω : filtTopVertFormZero m q s l) :
    (filtTopVertFormZeroSplitGrEquiv m q s l ω).2 = Submodule.Quotient.mk ω := by
  simp only [filtTopVertFormZeroSplitGrEquiv, LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply,
    LinearEquiv.symm_apply_eq]; apply Subtype.ext; simp only [grTopVertFormZeroEquivHomog_mk,
    filtTopVertFormZeroSplitEquiv, LinearEquiv.coe_ofLinearMap, LinearMap.coe_mk, AddHom.coe_mk]
theorem filtTopVertFormZeroSplitGrEquiv_symm_apply_coe (m q s l : ℕ)
    (x : prevFiltTopVertFormZero m q s l) (y : GrTopVertFormZero m q s l) :
    ((filtTopVertFormZeroSplitGrEquiv m q s l).symm (x, y) : TopVertForm m q s) =
      x.1 + (grTopVertFormZeroEquivHomog m q s l y).1 := by
  simp only [filtTopVertFormZeroSplitGrEquiv, filtTopVertFormZeroSplitEquiv,
    LinearEquiv.trans_symm, LinearEquiv.prodCongr_symm, LinearEquiv.symm_symm,
    LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply, LinearEquiv.refl_symm,
    LinearEquiv.refl_apply]; rfl
@[simp] theorem filtTopVertFormZeroSplitGrEquiv_symm_zero (m q s l : ℕ)
    (x : prevFiltTopVertFormZero m q s l) : (filtTopVertFormZeroSplitGrEquiv m q s l).symm (x, 0) =
      ⟨x.1, prevFiltTopVertFormZero_le_filtTopVertFormZero m q s l x.2⟩ :=
  Subtype.ext (by rw [filtTopVertFormZeroSplitGrEquiv_symm_apply_coe, LinearEquiv.map_zero,
    ZeroMemClass.coe_zero, add_zero])
end GradedAndSplittings

/-! ### 4. Section 3 properties, pure-shift $\bar I$, and Proposition `pro:IbarI` -/
section InteriorEulerFiltration
private theorem mem_support_contactForm_zero_mul {m q : ℕ} (α : Fin q) (ξ : ContactAlgebra m q)
    {S : Finset (ContactGen m q)}
    (hS : S ∈ ((contactAlgBasis m q).repr (contactForm α 0 * ξ)).support) : ⟨α, 0⟩ ∈ S := by
  rw [← basis_sum_repr ξ, Finset.mul_sum] at hS
  obtain ⟨_, _, hU⟩ := mem_support_repr_sum hS; rw [mul_smul_comm] at hU
  rw [(mem_support_contactForm_mul_basis (g := ⟨α, 0⟩) (mem_support_repr_smul hU)).2]
  exact Finset.mem_insert_self _ _
theorem interiorEuler_mem_topVertFormZero {m q s : ℕ} (ω : TopVertForm m q s) :
    interiorEuler m q s ω ∈ topVertFormZero m q s := by
  rw [mem_topVertFormZero]; intro S hS
  rw [coe_interiorEuler, interiorEulerAlg_eq_sum_of_support s (ω : ContactAlgebra m q)
    (((contactAlgBasis m q).repr (ω : ContactAlgebra m q)).support.biUnion id)
    fun _ hU _ hg ↦ Finset.mem_biUnion.mpr ⟨_, hU, hg⟩] at hS
  have hS1 := Finsupp.mem_support_iff.mpr hS; rw [LinearMapClass.map_smul_of_tower] at hS1
  obtain ⟨g, _, hgS⟩ := mem_support_repr_sum (Finsupp.support_smul hS1)
  exact (hasZeroOrderGen_iff S).mpr
    ⟨⟨g.fiber, 0⟩, mem_support_contactForm_zero_mul g.fiber _ hgS, rfl⟩
theorem functionalForms_le_topVertFormZero (m q s : ℕ) (hs : 1 ≤ s) :
    functionalForms m q s ≤ (topVertFormZero m q s).restrictScalars ℝ := fun ω hω ↦ by
  change ω ∈ topVertFormZero m q s; rw [← (mem_functionalForms_iff hs ω).mp hω]
  exact interiorEuler_mem_topVertFormZero ω
private theorem card_eq_one_of_mem_topVertForm_one {m q : ℕ} (ω : TopVertForm m q 1)
    {S : Finset (ContactGen m q)}
    (hS : (contactAlgBasis m q).repr (ω : ContactAlgebra m q) S ≠ 0) : S.card = 1 :=
  by_contra fun h ↦ hS ((mem_exteriorPower_iff_repr_eq_zero (ω : ContactAlgebra m q)).mp ω.2 S h)
theorem topVertFormZero_one_eq_filt_zero (m q : ℕ) :
    topVertFormZero m q 1 = filtTopVertForm m q 1 0 := by
  ext ω; simp only [mem_topVertFormZero, mem_filtTopVertForm]
  refine ⟨fun h S hS ↦ ?_, fun h S hS ↦ ?_⟩ <;>
      rcases Finset.card_eq_one.mp (card_eq_one_of_mem_topVertForm_one ω hS) with ⟨g, rfl⟩
  · obtain ⟨g', hg', hg'0⟩ := (hasZeroOrderGen_iff {g}).mp (h {g} hS)
    rcases Finset.mem_singleton.mp hg' with rfl
    rw [jetOrderSet_singleton, show g' = ⟨g'.fiber, 0⟩ from ContactGen.ext rfl hg'0,
      ContactGen.order_mk, MultiIndex.degree_zero]
  · have hle := h {g} hS
    rw [jetOrderSet_singleton, show g = ⟨g.fiber, g.jet⟩ from ContactGen.ext rfl rfl,
      ContactGen.order_mk, Nat.le_zero, MultiIndex.degree_eq_zero_iff] at hle
    exact (hasZeroOrderGen_iff {g}).mpr ⟨g, Finset.mem_singleton_self g, hle⟩
theorem functionalForms_one_eq_topVertFormZero (m q : ℕ) :
    functionalForms m q 1 = (topVertFormZero m q 1).restrictScalars ℝ := by
  refine le_antisymm (functionalForms_le_topVertFormZero m q 1 (le_refl 1)) fun ω hω ↦ ?_
  rw [mem_functionalForms_iff (le_refl 1)]; ext1; rw [coe_interiorEuler]
  conv_lhs => rw [← basis_sum_repr (ω : ContactAlgebra m q), map_sum]
  conv_rhs => rw [← basis_sum_repr (ω : ContactAlgebra m q)]
  refine Finset.sum_congr rfl fun S hS ↦ ?_; have hnz := Finsupp.mem_support_iff.mp hS
  rcases Finset.card_eq_one.mp (card_eq_one_of_mem_topVertForm_one ω hnz) with ⟨g, rfl⟩
  obtain ⟨g', hg', hg'0⟩ := (hasZeroOrderGen_iff {g}).mp (mem_topVertFormZero.mp hω {g} hnz)
  rcases Finset.mem_singleton.mp hg' with rfl
  rw [show g' = ⟨g'.fiber, 0⟩ from ContactGen.ext rfl hg'0, contactAlgBasis_singleton,
    interiorEulerAlg_smul_contactForm, signedIteratedTotalDeriv_zero]

/-- Pure-shift ($\mathcal{R}^\infty$-linear) graded interior Euler map on `ContactAlgebra m q`. -/
noncomputable def gradedInteriorEulerAlg (m q s : ℕ) :
    ContactAlgebra m q →ₗ[JetSmoothRing m q] ContactAlgebra m q :=
  (contactAlgBasis m q).constr (JetSmoothRing m q) fun S ↦ ((1 : ℝ) / (s : ℝ)) •
    ∑ g ∈ S, contactForm g.fiber 0 *
      signedIteratedShiftDeriv g.jet (contactContract g.fiber g.jet (contactAlgBasis m q S))
@[simp] theorem gradedInteriorEulerAlg_basis (m q s : ℕ) (S : Finset (ContactGen m q)) :
    gradedInteriorEulerAlg m q s (contactAlgBasis m q S) = ((1 : ℝ) / (s : ℝ)) •
      ∑ g ∈ S, contactForm g.fiber 0 *
        signedIteratedShiftDeriv g.jet (contactContract g.fiber g.jet (contactAlgBasis m q S)) := by
  simp [gradedInteriorEulerAlg]

private theorem mem_support_gradedInteriorEulerAlg_basis {m q s : ℕ}
    {S T : Finset (ContactGen m q)} (hT : T ∈ ((contactAlgBasis m q).repr
      (gradedInteriorEulerAlg m q s (contactAlgBasis m q S))).support) :
    T.card = S.card ∧ HasZeroOrderGen T ∧ jetOrderSet T = jetOrderSet S := by
  rw [gradedInteriorEulerAlg_basis, LinearMapClass.map_smul_of_tower] at hT
  obtain ⟨g, hgS, hgT⟩ := mem_support_repr_sum (Finsupp.support_smul hT)
  rw [contactContract_basis, ite_eq_left_iff.mpr (fun h ↦ absurd hgS h),
    LinearMap.map_smul_of_tower, mul_smul_comm, map_zsmul_unit, Units.smul_def] at hgT
  have h1 := Finsupp.support_smul hgT; rw [← basis_sum_repr
    (signedIteratedShiftDeriv g.jet (contactAlgBasis m q (S.erase g))), Finset.mul_sum] at h1
  obtain ⟨U, hU, hTU⟩ := mem_support_repr_sum h1; rw [mul_smul_comm] at hTU
  obtain ⟨hcardU, hsumU⟩ := signedIteratedShiftDeriv_basis_support_order g.jet hU
  obtain ⟨hg0U, rfl⟩ :=
    mem_support_contactForm_mul_basis (g := ⟨g.fiber, 0⟩) (mem_support_repr_smul hTU)
  refine ⟨by rw [Finset.card_insert_of_notMem hg0U, hcardU, Finset.card_erase_add_one hgS],
    (hasZeroOrderGen_iff _).mpr ⟨⟨g.fiber, 0⟩, Finset.mem_insert_self _ _, rfl⟩, ?_⟩
  rw [jetOrderSet_def, jetOrderSet_def, Finset.sum_insert hg0U, hsumU, ContactGen.order_mk,
    MultiIndex.degree_zero, zero_add,
    show MultiIndex.degree g.jet = g.order from (ContactGen.order_mk g.fiber g.jet).symm,
    add_comm, Finset.add_sum_erase S ContactGen.order hgS]
private theorem mem_support_gradedInteriorEulerAlg {m q s : ℕ} (ω : ContactAlgebra m q)
    {T : Finset (ContactGen m q)}
    (hT : T ∈ ((contactAlgBasis m q).repr (gradedInteriorEulerAlg m q s ω)).support) :
    ∃ S ∈ ((contactAlgBasis m q).repr ω).support,
      T.card = S.card ∧ HasZeroOrderGen T ∧ jetOrderSet T = jetOrderSet S := by
  rw [← basis_sum_repr ω, map_sum] at hT
  obtain ⟨S, hS, hST⟩ := mem_support_repr_sum hT; rw [map_smul] at hST
  exact ⟨S, hS, mem_support_gradedInteriorEulerAlg_basis (mem_support_repr_smul hST)⟩
theorem gradedInteriorEulerAlg_mem_exteriorPower {m q s : ℕ} {ω : ContactAlgebra m q}
    (hω : ω ∈ ⋀[JetSmoothRing m q]^s (ContactOneForm m q)) :
    gradedInteriorEulerAlg m q s ω ∈ ⋀[JetSmoothRing m q]^s (ContactOneForm m q) := by
  rw [mem_exteriorPower_iff_repr_eq_zero] at hω ⊢; intro T hT; by_contra hnz
  obtain ⟨S, hS, hcard, _⟩ := mem_support_gradedInteriorEulerAlg ω (Finsupp.mem_support_iff.mpr hnz)
  exact (Finsupp.mem_support_iff.mp hS) (hω S (hcard ▸ hT))

/-- Pure-shift ($\mathcal{R}^\infty$-linear) graded interior Euler map on `TopVertForm m q s`. -/
noncomputable def gradedInteriorEulerTop (m q s : ℕ) :
    TopVertForm m q s →ₗ[JetSmoothRing m q] TopVertForm m q s where
  toFun ω := ⟨gradedInteriorEulerAlg m q s (ω : ContactAlgebra m q),
    gradedInteriorEulerAlg_mem_exteriorPower ω.2⟩
  map_add' _ _ := Subtype.ext (by simp)
  map_smul' _ _ := Subtype.ext (by simp)
@[simp] theorem coe_gradedInteriorEulerTop {m q s : ℕ} (ω : TopVertForm m q s) :
    (gradedInteriorEulerTop m q s ω : ContactAlgebra m q) =
      gradedInteriorEulerAlg m q s (ω : ContactAlgebra m q) := by
  simp only [gradedInteriorEulerTop, LinearMap.coe_mk, AddHom.coe_mk]
private theorem gradedInteriorEulerTop_mem_bySupport {m q s : ℕ}
    {P Q : Finset (ContactGen m q) → Prop}
    (hPQ : ∀ {S T}, P S → T.card = S.card → HasZeroOrderGen T → jetOrderSet T = jetOrderSet S → Q T)
    {ω : TopVertForm m q s} (hω : ω ∈ topVertFormBySupport m q s P) :
    gradedInteriorEulerTop m q s ω ∈ topVertFormBySupport m q s Q := by
  rw [mem_topVertFormBySupport] at hω ⊢; intro T hT; rw [coe_gradedInteriorEulerTop] at hT
  obtain ⟨S, hS, hc, hz, ho⟩ :=
    mem_support_gradedInteriorEulerAlg (ω : ContactAlgebra m q) (Finsupp.mem_support_iff.mpr hT)
  exact hPQ (hω S (Finsupp.mem_support_iff.mp hS)) hc hz ho
theorem gradedInteriorEulerAlg_mem_topVertFormZero {m q s : ℕ} (ω : TopVertForm m q s) :
    gradedInteriorEulerTop m q s ω ∈ topVertFormZero m q s :=
  (topVertFormZero_eq_bySupport m q s).symm ▸ gradedInteriorEulerTop_mem_bySupport
    (P := fun _ ↦ True) (fun _ _ hz _ ↦ hz) (mem_topVertFormBySupport.mpr fun _ _ ↦ trivial)
theorem gradedInteriorEulerAlg_mem_homogTopVertForm {m q s l : ℕ} {ω : TopVertForm m q s}
    (hω : ω ∈ homogTopVertForm m q s l) :
    gradedInteriorEulerTop m q s ω ∈ homogTopVertForm m q s l :=
  (homogTopVertForm_eq_bySupport m q s l).symm ▸ gradedInteriorEulerTop_mem_bySupport
    (fun h _ _ ho ↦ ho.trans h) ((homogTopVertForm_eq_bySupport m q s l) ▸ hω)
private theorem gradedInteriorEulerTop_mem_order {m q s : ℕ} (R : ℕ → Prop)
    {ω : TopVertForm m q s} (hω : ω ∈ topVertFormBySupport m q s (fun S ↦ R (jetOrderSet S))) :
    gradedInteriorEulerTop m q s ω ∈ topVertFormBySupport m q s (fun S ↦ R (jetOrderSet S)) :=
  gradedInteriorEulerTop_mem_bySupport (fun h _ _ ho ↦ ho ▸ h) hω
private theorem gradedInteriorEulerTop_mem_filt {m q s l : ℕ} {ω : TopVertForm m q s}
    (hω : ω ∈ filtTopVertForm m q s l) : gradedInteriorEulerTop m q s ω ∈ filtTopVertForm m q s l :=
  (filtTopVertForm_eq_bySupport m q s l).symm ▸
    gradedInteriorEulerTop_mem_order (· ≤ l) ((filtTopVertForm_eq_bySupport m q s l) ▸ hω)
private theorem interiorEulerAlg_sub_gradedInteriorEulerAlg_smul_basis {m q s l : ℕ}
    (f : JetSmoothRing m q) {S : Finset (ContactGen m q)} (hS : jetOrderSet S ≤ l)
    {T : Finset (ContactGen m q)}
    (hT : T ∈ ((contactAlgBasis m q).repr (interiorEulerAlg s (f • contactAlgBasis m q S) -
      gradedInteriorEulerAlg m q s (f • contactAlgBasis m q S))).support) :
    HasZeroOrderGen T ∧ jetOrderSet T < l := by
  rw [interiorEulerAlg_smul_basis, map_smul, gradedInteriorEulerAlg_basis, smul_comm f, ← smul_sub,
    Finset.smul_sum, ← Finset.sum_sub_distrib] at hT
  simp_rw [← mul_smul_comm, ← mul_sub] at hT; rw [LinearMapClass.map_smul_of_tower] at hT
  obtain ⟨g, hgS, hT1⟩ := mem_support_repr_sum (Finsupp.support_smul hT)
  refine ⟨(hasZeroOrderGen_iff T).mpr
    ⟨⟨g.fiber, 0⟩, mem_support_contactForm_zero_mul g.fiber _ hT1, rfl⟩, ?_⟩
  rw [contactContract_basis, ite_eq_left_iff.mpr (fun h ↦ absurd hgS h), smul_comm f,
    map_zsmul_unit, map_zsmul_unit, smul_comm f, ← smul_sub, mul_smul_comm, map_zsmul_unit,
    Units.smul_def] at hT1
  have hsub := signedIteratedFormTotalDeriv_smul_basis g.jet f (S.erase g)
  rw [← Finset.add_sum_erase _ _ (MultiIndex.mem_iicFinset_iff.mpr (fun _ ↦ Nat.zero_le _) :
      (0 : MultiIndex m) ∈ MultiIndex.iicFinset g.jet),
    show (∏ i : Fin m, Nat.choose (g.jet i) ((0 : MultiIndex m) i)) •
      (signedIteratedTotalDeriv 0 f • signedIteratedShiftDeriv (g.jet - 0)
        (contactAlgBasis m q (S.erase g))) = f • signedIteratedShiftDeriv g.jet
      (contactAlgBasis m q (S.erase g)) by simp [signedIteratedTotalDeriv_zero,
        show g.jet - (0 : MultiIndex m) = g.jet from funext fun _ ↦ Nat.sub_zero _]] at hsub
  have hT2 := Finsupp.support_smul hT1; rw [hsub, add_sub_cancel_left, Finset.mul_sum] at hT2
  obtain ⟨K, hK, hKT⟩ := mem_support_repr_sum hT2
  have hKne : K ≠ 0 := (Finset.mem_erase.mp hK).1
  have hKle : K ≤ g.jet := MultiIndex.mem_iicFinset_iff.mp (Finset.mem_erase.mp hK).2
  rw [mul_smul_comm, mul_smul_comm] at hKT
  have hT3 := mem_support_repr_smul (mem_support_repr_smul hKT)
  rw [← basis_sum_repr (signedIteratedShiftDeriv (g.jet - K) (contactAlgBasis m q (S.erase g))),
    Finset.mul_sum] at hT3
  obtain ⟨U, hU, hTU⟩ := mem_support_repr_sum hT3; rw [mul_smul_comm] at hTU
  obtain ⟨_, hsumU⟩ := signedIteratedShiftDeriv_basis_support_order (g.jet - K) hU
  obtain ⟨hg0U, rfl⟩ :=
    mem_support_contactForm_mul_basis (g := ⟨g.fiber, 0⟩) (mem_support_repr_smul hTU)
  have hKpos : 0 < MultiIndex.degree K :=
    by_contra fun h0 ↦ hKne (MultiIndex.degree_eq_zero_iff.mp (Nat.eq_zero_of_not_pos h0))
  have hdeg_lt : MultiIndex.degree (g.jet - K) < g.order := by
    rw [MultiIndex.degree_sub hKle]
    have : MultiIndex.degree K ≤ MultiIndex.degree g.jet := Finset.sum_le_sum fun i _ ↦ hKle i
    change MultiIndex.degree g.jet - MultiIndex.degree K < MultiIndex.degree g.jet; omega
  have hsumS : S.sum ContactGen.order = (S.erase g).sum ContactGen.order + g.order := by
    rw [add_comm, Finset.add_sum_erase S ContactGen.order hgS]
  rw [jetOrderSet_def] at hS ⊢; rw [Finset.sum_insert hg0U,
    show ContactGen.order ⟨g.fiber, 0⟩ = 0 from MultiIndex.degree_zero, zero_add, hsumU]; omega
theorem interiorEuler_sub_gradedInteriorEulerAlg_mem_prevFilt {m q s l : ℕ}
    {ω : TopVertForm m q s} (hω : ω ∈ filtTopVertForm m q s l) :
    interiorEuler m q s ω - gradedInteriorEulerTop m q s ω ∈ prevFiltTopVertFormZero m q s l := by
  rw [mem_prevFiltTopVertFormZero, mem_topVertFormZero, mem_prevFiltTopVertForm]
  suffices h : ∀ T, (contactAlgBasis m q).repr ((interiorEuler m q s ω -
      gradedInteriorEulerTop m q s ω : TopVertForm m q s) : ContactAlgebra m q) T ≠ 0 →
      HasZeroOrderGen T ∧ jetOrderSet T < l from ⟨fun T hT ↦ (h T hT).1, fun T hT ↦ (h T hT).2⟩
  intro T hT; rw [Submodule.coe_sub, coe_interiorEuler, coe_gradedInteriorEulerTop] at hT
  have hTsupp : T ∈ ((contactAlgBasis m q).repr (interiorEulerAlg s (ω : ContactAlgebra m q) -
      gradedInteriorEulerAlg m q s (ω : ContactAlgebra m q))).support :=
    Finsupp.mem_support_iff.mpr hT
  conv_lhs at hTsupp => rw [← basis_sum_repr (ω : ContactAlgebra m q), map_sum, map_sum,
    ← Finset.sum_sub_distrib]
  obtain ⟨S, hS, hST⟩ := mem_support_repr_sum hTsupp
  exact interiorEulerAlg_sub_gradedInteriorEulerAlg_smul_basis _
    (mem_filtTopVertForm.mp hω S (Finsupp.mem_support_iff.mp hS)) hST
theorem interiorEuler_mem_filtTopVertFormZero {m q s l : ℕ} {ω : TopVertForm m q s}
    (hω : ω ∈ filtTopVertForm m q s l) : interiorEuler m q s ω ∈ filtTopVertFormZero m q s l := by
  simpa using add_mem (prevFiltTopVertFormZero_le_filtTopVertFormZero m q s l
      (interiorEuler_sub_gradedInteriorEulerAlg_mem_prevFilt hω))
    (mem_filtTopVertFormZero.mpr ⟨gradedInteriorEulerAlg_mem_topVertFormZero ω,
      gradedInteriorEulerTop_mem_filt hω⟩)
theorem prop_IbarI_part1 {m q s l : ℕ} {ω : TopVertForm m q s}
    (hω : ω ∈ filtTopVertFormZero m q s l) : interiorEuler m q s ω ∈ filtTopVertFormZero m q s l :=
  interiorEuler_mem_filtTopVertFormZero (mem_filtTopVertFormZero.mp hω).2
theorem map_interiorEuler_filtTopVertFormZero_le (m q s l : ℕ) :
    ((filtTopVertFormZero m q s l).restrictScalars ℝ).map (interiorEuler m q s) ≤
      (filtTopVertFormZero m q s l).restrictScalars ℝ :=
  fun _ ⟨_, hω, h⟩ ↦ h ▸ prop_IbarI_part1 hω
private noncomputable def gradedMapQ {m q s : ℕ}
    (F P : Submodule (JetSmoothRing m q) (TopVertForm m q s))
    (hF : ∀ ω ∈ F, gradedInteriorEulerTop m q s ω ∈ F)
    (hP : ∀ ω : F, ω.1 ∈ P → gradedInteriorEulerTop m q s ω.1 ∈ P) :
    (F ⧸ P.comap F.subtype) →ₗ[JetSmoothRing m q] (F ⧸ P.comap F.subtype) :=
  Submodule.mapQ _ _ ((gradedInteriorEulerTop m q s).restrict hF) fun ω hω ↦ hP ω hω
private theorem gradedMapQ_mk {m q s : ℕ} {F P : Submodule (JetSmoothRing m q) (TopVertForm m q s)}
    {hF hP} (ω : F) : gradedMapQ F P hF hP (Submodule.Quotient.mk ω) =
      Submodule.Quotient.mk ⟨gradedInteriorEulerTop m q s ω.1, hF ω.1 ω.2⟩ :=
  (Submodule.mapQ_apply _ _ ((gradedInteriorEulerTop m q s).restrict hF) ω).trans
    (congrArg Submodule.Quotient.mk (LinearMap.restrict_apply hF ω))
private theorem gradedMapQ_mk_interiorEuler {m q s : ℕ}
    {F P : Submodule (JetSmoothRing m q) (TopVertForm m q s)} {hF hP}
    (hsub : ∀ ω : F, interiorEuler m q s ω.1 - gradedInteriorEulerTop m q s ω.1 ∈ P)
    (ω : F) (hI : interiorEuler m q s ω.1 ∈ F) : gradedMapQ F P hF hP (Submodule.Quotient.mk ω) =
      Submodule.Quotient.mk ⟨interiorEuler m q s ω.1, hI⟩ := by
  rw [gradedMapQ_mk, Submodule.Quotient.eq, Submodule.mem_comap, Submodule.subtype_apply,
    Submodule.coe_sub]; simpa [neg_sub] using P.neg_mem (hsub ω)

/-- The induced $\mathcal{R}^\infty$-linear operator $\bar{I}_l$ on $\mathrm{Gr}^l \Omega^{m,s}_0$
(`pro:IbarI`, `filt.tex:390`). -/
noncomputable def gradedInteriorEuler (m q s l : ℕ) :
    GrTopVertFormZero m q s l →ₗ[JetSmoothRing m q] GrTopVertFormZero m q s l :=
  gradedMapQ (filtTopVertFormZero m q s l) (prevFiltTopVertFormZero m q s l)
    (fun _ hω ↦ mem_filtTopVertFormZero.mpr ⟨gradedInteriorEulerAlg_mem_topVertFormZero _,
      gradedInteriorEulerTop_mem_filt (mem_filtTopVertFormZero.mp hω).2⟩)
    fun _ hω ↦ mem_prevFiltTopVertFormZero.mpr ⟨gradedInteriorEulerAlg_mem_topVertFormZero _,
      (prevFiltTopVertForm_eq_bySupport m q s l).symm ▸ gradedInteriorEulerTop_mem_order (· < l)
        ((prevFiltTopVertForm_eq_bySupport m q s l) ▸ (mem_prevFiltTopVertFormZero.mp hω).2)⟩
theorem gradedInteriorEuler_mk (m q s l : ℕ) (ω : filtTopVertFormZero m q s l) :
    gradedInteriorEuler m q s l (Submodule.Quotient.mk ω) =
      Submodule.Quotient.mk ⟨interiorEuler m q s ω.1, prop_IbarI_part1 ω.2⟩ := by
  rw [gradedInteriorEuler]; exact gradedMapQ_mk_interiorEuler
    (fun ω ↦ interiorEuler_sub_gradedInteriorEulerAlg_mem_prevFilt
      (mem_filtTopVertFormZero.mp ω.2).2) ω (prop_IbarI_part1 ω.2)
theorem gradedInteriorEuler_idem {m q s l : ℕ} (hs : 1 ≤ s) (x : GrTopVertFormZero m q s l) :
    gradedInteriorEuler m q s l (gradedInteriorEuler m q s l x) = gradedInteriorEuler m q s l x :=
  Submodule.Quotient.induction_on _ x fun ω ↦ by
    rw [gradedInteriorEuler_mk, gradedInteriorEuler_mk]
    exact congrArg Submodule.Quotient.mk (Subtype.ext (interiorEuler_idem hs ω.1))

/-- The induced $\mathcal{R}^\infty$-linear operator $\bar{I}_l$ on $\mathrm{Gr}^l \Omega^{m,s}$. -/
noncomputable def gradedInteriorEulerAll (m q s l : ℕ) :
    GrTopVertForm m q s l →ₗ[JetSmoothRing m q] GrTopVertForm m q s l :=
  gradedMapQ (filtTopVertForm m q s l) (prevFiltTopVertForm m q s l)
    (fun _ hω ↦ gradedInteriorEulerTop_mem_filt hω) fun _ hω ↦
      (prevFiltTopVertForm_eq_bySupport m q s l).symm ▸
        gradedInteriorEulerTop_mem_order (· < l) ((prevFiltTopVertForm_eq_bySupport m q s l) ▸ hω)
theorem gradedInteriorEulerAll_mk (m q s l : ℕ) (ω : filtTopVertForm m q s l) :
    gradedInteriorEulerAll m q s l (Submodule.Quotient.mk ω) = Submodule.Quotient.mk
      ⟨interiorEuler m q s ω.1,
        (mem_filtTopVertFormZero.mp (interiorEuler_mem_filtTopVertFormZero ω.2)).2⟩ := by
  rw [gradedInteriorEulerAll]; exact gradedMapQ_mk_interiorEuler (fun ω ↦
    (mem_prevFiltTopVertFormZero.mp (interiorEuler_sub_gradedInteriorEulerAlg_mem_prevFilt ω.2)).2)
    ω (mem_filtTopVertFormZero.mp (interiorEuler_mem_filtTopVertFormZero ω.2)).2
theorem gradedInteriorEulerAll_idem {m q s l : ℕ} (hs : 1 ≤ s) (x : GrTopVertForm m q s l) :
    gradedInteriorEulerAll m q s l (gradedInteriorEulerAll m q s l x) =
      gradedInteriorEulerAll m q s l x := Submodule.Quotient.induction_on _ x fun ω ↦ by
  rw [gradedInteriorEulerAll_mk, gradedInteriorEulerAll_mk]
  exact congrArg Submodule.Quotient.mk (Subtype.ext (interiorEuler_idem hs ω.1))
private theorem projSupport_gradedInteriorEulerTop {m q s l : ℕ} {ω : TopVertForm m q s}
    (hω : ω ∈ filtTopVertForm m q s l) :
    projSupport m q s (fun S ↦ jetOrderSet S = l) (gradedInteriorEulerTop m q s ω) =
      gradedInteriorEulerTop m q s (projSupport m q s (fun S ↦ jetOrderSet S = l) ω) := by
  have hsplit := (projSupport_add_split m q s (fun S ↦ jetOrderSet S ≤ l)
    (fun S ↦ jetOrderSet S < l) (fun S ↦ jetOrderSet S = l) (fun _ _ h ↦ absurd h.2 h.1.ne)
    (fun _ h ↦ lt_or_eq_of_le h) ((filtTopVertForm_eq_bySupport m q s l) ▸ hω)).symm
  have h1 := projSupport_eq_zero_of_disjoint (P := fun S ↦ jetOrderSet S = l)
    (Q := fun S ↦ jetOrderSet S < l) (fun _ h ↦ by omega) (gradedInteriorEulerTop_mem_order
      (· < l) (projSupport_mem_topVertFormBySupport m q s (fun S ↦ jetOrderSet S < l) ω))
  have h2 := projSupport_eq_self_of_mem (P := fun S ↦ jetOrderSet S = l)
    ((homogTopVertForm_eq_bySupport m q s l) ▸ gradedInteriorEulerAlg_mem_homogTopVertForm
      ((homogTopVertForm_eq_bySupport m q s l).symm ▸
        projSupport_mem_topVertFormBySupport m q s (fun S ↦ jetOrderSet S = l) ω))
  conv_lhs => rw [hsplit, map_add, map_add, h1, h2, zero_add]
theorem gradedInteriorEuler_eq_gradedInteriorEulerAlg (m q s l : ℕ)
    (x : GrTopVertFormZero m q s l) :
    (grTopVertFormZeroEquivHomog m q s l (gradedInteriorEuler m q s l x) : ContactAlgebra m q) =
      gradedInteriorEulerAlg m q s
        ((grTopVertFormZeroEquivHomog m q s l x : TopVertForm m q s) : ContactAlgebra m q) :=
  Submodule.Quotient.induction_on _ x fun ω ↦ by
    rw [gradedInteriorEuler, gradedMapQ_mk, grTopVertFormZeroEquivHomog_mk,
      grTopVertFormZeroEquivHomog_mk]; exact congrArg Subtype.val
        (projSupport_gradedInteriorEulerTop (mem_filtTopVertFormZero.mp ω.2).2)
theorem gradedInteriorEulerAll_eq_gradedInteriorEulerAlg (m q s l : ℕ)
    (x : GrTopVertForm m q s l) :
    (grTopVertFormEquivHomog m q s l (gradedInteriorEulerAll m q s l x) : ContactAlgebra m q) =
      gradedInteriorEulerAlg m q s
        ((grTopVertFormEquivHomog m q s l x : TopVertForm m q s) : ContactAlgebra m q) :=
  Submodule.Quotient.induction_on _ x fun ω ↦ by
    rw [gradedInteriorEulerAll, gradedMapQ_mk, grTopVertFormEquivHomog_mk,
      grTopVertFormEquivHomog_mk]
    exact congrArg Subtype.val (projSupport_gradedInteriorEulerTop ω.2)
private theorem contactContract_fin_prod {m q : ℕ} (β : Fin q) (J : MultiIndex m) :
    ∀ {n : ℕ} (α : Fin n → Fin q) (I : Fin n → MultiIndex m), contactContract β J
        (List.ofFn fun k : Fin n ↦ contactForm (m := m) (q := q) (α k) (I k)).prod =
      ∑ k : Fin n, ((-1 : ℝ) ^ k.val) • (if α k = β ∧ I k = J then ((List.ofFn fun j : Fin n ↦
        contactForm (m := m) (q := q) (α j) (I j)).eraseIdx k.val).prod else 0)
  | 0, _, _ => by
    simp only [List.ofFn_zero, List.prod_nil, Finset.univ_eq_empty, Finset.sum_empty]
    rw [← contactAlgBasis_empty m q]; exact contactContract_basis_of_not_mem (by simp)
  | n + 1, α, I => by
    rw [List.ofFn_succ, List.prod_cons, contactContract_contactForm_mul,
      contactContract_fin_prod β J (fun k ↦ α k.succ) (fun k ↦ I k.succ), Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_smul, List.eraseIdx_zero, Fin.val_succ, pow_succ',
      neg_one_mul, neg_smul, List.eraseIdx_cons_succ, List.prod_cons, Finset.mul_sum,
      Finset.sum_neg_distrib, mul_smul_comm, mul_ite, mul_zero, sub_eq_add_neg]
    congr 1; split_ifs <;> simp
private theorem gradedInteriorEulerAlg_eq_sum_of_support {m q : ℕ} (s : ℕ)
    (ω : ContactAlgebra m q) (T : Finset (ContactGen m q))
    (hT : ∀ S ∈ ((contactAlgBasis m q).repr ω).support, S ⊆ T) :
    gradedInteriorEulerAlg m q s ω = ((1 : ℝ) / (s : ℝ)) • ∑ g ∈ T, contactForm g.fiber 0 *
      signedIteratedShiftDeriv g.jet (contactContract g.fiber g.jet ω) := by
  conv_lhs => rw [← basis_sum_repr ω, map_sum]
  conv_rhs => rw [← basis_sum_repr ω]
  simp_rw [map_sum, map_smul, Finset.mul_sum, mul_smul_comm, gradedInteriorEulerAlg_basis]
  rw [Finset.sum_comm, Finset.smul_sum]; refine Finset.sum_congr rfl fun S hS ↦ ?_
  rw [← Finset.smul_sum, smul_comm]; congr 2; exact Finset.sum_subset (hT S hS) fun g _ hgS ↦ by
    rw [contactContract_basis_of_not_mem (by simpa using hgS), map_zero, mul_zero]
theorem gradedInteriorEulerAlg_mul_prod {m q s : ℕ} (f : JetSmoothRing m q) (α₀ : Fin q)
    (α : Fin s → Fin q) (I : Fin s → MultiIndex m) :
    gradedInteriorEulerAlg m q (s + 1) (f • (contactForm α₀ 0 *
        (List.ofFn fun k : Fin s ↦ contactForm (m := m) (q := q) (α k) (I k)).prod)) =
      ((1 : ℝ) / ((s + 1 : ℕ) : ℝ)) • (f • (contactForm α₀ 0 *
          (List.ofFn fun k : Fin s ↦ contactForm (m := m) (q := q) (α k) (I k)).prod +
        ∑ k : Fin s, ((-1 : ℝ) ^ (k.val + 1)) • (contactForm (α k) 0 *
          signedIteratedShiftDeriv (I k) (contactForm α₀ 0 * ((List.ofFn fun j : Fin s ↦
            contactForm (m := m) (q := q) (α j) (I j)).eraseIdx k.val).prod)))) := by
  rw [map_smul]; conv_rhs => rw [smul_comm]
  congr 1; let α' : Fin (s + 1) → Fin q := Fin.cons α₀ α
  let I' : Fin (s + 1) → MultiIndex m := Fin.cons 0 I
  let T : Finset (ContactGen m q) := Finset.univ.image fun k : Fin (s + 1) ↦ ⟨α' k, I' k⟩
  have hprod : contactForm α₀ 0 * (List.ofFn fun k : Fin s ↦ contactForm (α k) (I k)).prod =
      (List.ofFn fun k : Fin (s + 1) ↦ contactForm (α' k) (I' k)).prod := by
    rw [List.ofFn_succ, List.prod_cons]; rfl
  have hsupp : ∀ S ∈ ((contactAlgBasis m q).repr
      (List.ofFn fun k : Fin (s + 1) ↦ contactForm (α' k) (I' k)).prod).support, S ⊆ T := by
    rcases list_prod_contactForm_eq_zero_or_basis (s + 1) α' I' with
        h0 | ⟨_, _, _, _, hmem1, _, hprod0⟩
    · rw [h0]; simp
    · intro S hS; rw [hprod0, map_zsmul_unit, Units.smul_def, Module.Basis.repr_self] at hS
      obtain rfl :=
        Finset.mem_singleton.mp (Finsupp.support_single_subset (Finsupp.support_smul hS))
      exact fun g hg ↦ let ⟨k, hk⟩ := hmem1 g hg; hk ▸ Finset.mem_image_of_mem _ (Finset.mem_univ k)
  rw [hprod, gradedInteriorEulerAlg_eq_sum_of_support (s + 1) _ T hsupp]; congr 1
  simp_rw [contactContract_fin_prod, map_sum, LinearMap.map_smul_of_tower, Finset.mul_sum,
    mul_smul_comm]; rw [Finset.sum_comm]
  have hcol : ∀ k : Fin (s + 1), (∑ g ∈ T, ((-1 : ℝ) ^ k.val) • (contactForm g.fiber 0 *
      signedIteratedShiftDeriv g.jet (if α' k = g.fiber ∧ I' k = g.jet then
        ((List.ofFn fun j : Fin (s + 1) ↦ contactForm (α' j) (I' j)).eraseIdx k.val).prod
      else 0))) = ((-1 : ℝ) ^ k.val) • (contactForm (α' k) 0 * signedIteratedShiftDeriv (I' k)
        ((List.ofFn fun j : Fin (s + 1) ↦ contactForm (α' j) (I' j)).eraseIdx k.val).prod) :=
      fun k ↦ by
    rw [← Finset.smul_sum]; congr 1; rw [Finset.sum_eq_single ⟨α' k, I' k⟩]
    · simp
    · intro g _ hne; simp [show ¬(α' k = g.fiber ∧ I' k = g.jet) from
        fun h ↦ hne (ContactGen.ext h.1 h.2).symm]
    · exact fun h ↦ absurd (Finset.mem_image_of_mem _ (Finset.mem_univ k)) h
  simp_rw [hcol, Fin.sum_univ_succ]; simp [α', I', signedIteratedShiftDeriv_zero, List.ofFn_succ]
theorem exists_interiorEuler_not_ringLinear {m q : ℕ} (hm : 1 ≤ m) (hq : 1 ≤ q) :
    ∃ (f : JetSmoothRing m q) (ω : TopVertForm m q 2), ω ∈ filtTopVertFormZero m q 2 3 ∧
      interiorEuler m q 2 (f • ω) ≠ f • interiorEuler m q 2 ω ∧
      f • interiorEuler m q 2 ω ∉ functionalForms m q 2 := by
  let i₀ : Fin m := ⟨0, hm⟩; let α₀ : Fin q := ⟨0, hq⟩; let I₁ : MultiIndex m := Pi.single i₀ 1
  let I₂ := I₁ + I₁; let I₃ := I₂ + I₁; let g₀ : ContactGen m q := ⟨α₀, 0⟩
  let g₁ : ContactGen m q := ⟨α₀, I₃⟩; let g₂ : ContactGen m q := ⟨α₀, I₂⟩
  have hne01 : g₀ ≠ g₁ := ne_of_lt (ContactGen.lt_of_order_lt (by simp [g₀, g₁, I₃, I₂, I₁]))
  have h03 : (0 : MultiIndex m) ≠ I₃ :=
    fun h ↦ by simpa [I₃, I₂, I₁] using congrArg MultiIndex.degree h
  have hb_pair (J : MultiIndex m) (hlt : g₀ < ⟨α₀, J⟩) : contactAlgBasis m q {g₀, ⟨α₀, J⟩} =
      contactForm α₀ 0 * contactForm α₀ J := by rw [contactAlgBasis_def,
    TauCeti.ExteriorAlgebra.basis_pair (contactOneFormBasis m q) hlt, contactOneFormBasis_apply,
    contactOneFormBasis_apply, ← contactForm_def, ← contactForm_def]
  have hb3 := hb_pair I₃ (ContactGen.lt_of_order_lt (by simp [g₀, I₃, I₂, I₁]))
  have hb2 := hb_pair I₂ (ContactGen.lt_of_order_lt (by simp [g₀, I₂, I₁]))
  let ω : TopVertForm m q 2 := basisTopVert {g₀, g₁} (Finset.card_pair hne01)
  have hω_mem : ω ∈ filtTopVertFormZero m q 2 3 := by
    rw [mem_filtTopVertFormZero, mem_topVertFormZero, mem_filtTopVertForm]
    refine ⟨fun S hS ↦ ?_, fun S hS ↦ ?_⟩ <;> have heq : S = {g₀, g₁} :=
      by_contra fun h ↦ hS (by simp [ω, basisTopVert, Module.Basis.repr_self, h])
    · exact heq ▸ (hasZeroOrderGen_iff _).mpr ⟨g₀, Finset.mem_insert_self _ _, rfl⟩
    · rw [heq, jetOrderSet_def, Finset.sum_pair hne01]; simp [g₀, g₁, I₃, I₂, I₁]
  have hcc0 : contactContract α₀ 0 (contactAlgBasis m q {g₀, g₁}) = contactForm α₀ I₃ := by
    rw [hb3, contactContract_contactForm_mul, contactContract_contactForm]; simp [h03.symm]
  have hcc3 : contactContract α₀ I₃ (contactAlgBasis m q {g₀, g₁}) = -(contactForm α₀ 0) := by
    rw [hb3, contactContract_contactForm_mul, contactContract_contactForm]; simp [h03]
  have hI2 : I₂ = I₁ + I₁ := rfl; have hI3 : I₃ = I₂ + I₁ := rfl
  have hIc : ∀ c : JetSmoothRing m q, (interiorEuler m q 2 (c • ω) : ContactAlgebra m q) =
      ((1 : ℝ) / ((2 : ℕ) : ℝ)) • (c • contactAlgBasis m q {g₀, g₁} + contactForm α₀ 0 *
        formTotalDeriv i₀ (formTotalDeriv i₀ (formTotalDeriv i₀ (c • contactForm α₀ 0)))) :=
      fun c ↦ by rw [coe_interiorEuler, Submodule.coe_smul, show (ω : ContactAlgebra m q) =
        contactAlgBasis m q {g₀, g₁} from rfl, interiorEulerAlg_smul_basis, Finset.sum_pair hne01,
        show g₀.fiber = α₀ from rfl, show g₀.jet = 0 from rfl, show g₁.jet = I₃ from rfl, hcc0,
        hcc3, signedIteratedFormTotalDeriv_zero, mul_smul_comm, smul_neg, map_neg, hI3, hI2,
        signedIteratedFormTotalDeriv_add_single, signedIteratedFormTotalDeriv_add_single,
        signedIteratedFormTotalDeriv_single]; simp only [map_neg, neg_neg]; rw [← hI2, ← hI3, ← hb3]
  have hIω : interiorEuler m q 2 ω = ω := by
    ext1; have h := hIc 1; simp only [one_smul, formTotalDeriv_contactForm, zero_add] at h
    rw [← hI2, ← hI3, ← hb3, ← two_nsmul, ← Nat.cast_smul_eq_nsmul ℝ 2, smul_smul,
      show ((1 : ℝ) / ((2 : ℕ) : ℝ)) * (2 : ℕ) = 1 by norm_num, one_smul] at h; exact h
  let f : JetSmoothRing m q := baseCoord i₀
  have hf : totalDerivOp i₀ f = 1 := by simp [f, totalDerivOp_baseCoord]
  have hstep3 : formTotalDeriv i₀ (formTotalDeriv i₀ (formTotalDeriv i₀ (f • contactForm α₀ 0))) =
      (3 : ℝ) • contactForm α₀ I₂ + f • contactForm α₀ I₃ := by
    have h1 : formTotalDeriv i₀ (f • contactForm α₀ 0) = contactForm α₀ 0 + f • contactForm α₀ I₁ :=
      by rw [formTotalDeriv_smul_ring, hf, one_smul, formTotalDeriv_contactForm, zero_add]
    rw [h1, map_add, formTotalDeriv_contactForm, formTotalDeriv_smul_ring, hf, one_smul,
      formTotalDeriv_contactForm, zero_add, ← add_assoc, ← two_smul ℝ, hI2, map_add, map_smul,
      formTotalDeriv_contactForm, formTotalDeriv_smul_ring, hf, one_smul,
      formTotalDeriv_contactForm, ← hI2, ← hI3, ← add_assoc, show (2 : ℝ) • contactForm
        (m := m) (q := q) α₀ I₂ + contactForm α₀ I₂ = (3 : ℝ) • contactForm α₀ I₂ by module]
  have hIfω : (interiorEuler m q 2 (f • ω) : ContactAlgebra m q) =
      f • contactAlgBasis m q {g₀, g₁} + ((3 : ℝ) / 2) • contactAlgBasis m q {g₀, g₂} := by
    have h := hIc f; rw [hstep3, mul_add, mul_smul_comm, mul_smul_comm, ← hb2, ← hb3,
      add_left_comm, ← two_nsmul, ← Nat.cast_smul_eq_nsmul ℝ 2, smul_add, smul_smul, smul_smul,
      add_comm, show ((1 : ℝ) / ((2 : ℕ) : ℝ)) * (2 : ℕ) = 1 by norm_num, one_smul,
      show ((1 : ℝ) / ((2 : ℕ) : ℝ)) * 3 = 3 / 2 by norm_num] at h; exact h
  have hpair_ne : ({g₀, g₁} : Finset (ContactGen m q)) ≠ {g₀, g₂} := fun h ↦ by
    rcases Finset.mem_insert.mp (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self g₁)) with
      h1 | h1 <;> [exact absurd (congrArg ContactGen.order h1) (by simp [g₀, g₁, I₃, I₂, I₁]);
        exact absurd (congrArg ContactGen.order (Finset.mem_singleton.mp h1))
          (by simp [g₁, g₂, I₃, I₂, I₁])]
  have hneq : interiorEuler m q 2 (f • ω) ≠ f • interiorEuler m q 2 ω := by
    rw [hIω]; intro heq; have hr := congrArg (fun x : TopVertForm m q 2 ↦
      (contactAlgBasis m q).repr (x : ContactAlgebra m q) {g₀, g₂}) heq
    rw [hIfω, Submodule.coe_smul, show (ω : ContactAlgebra m q) = contactAlgBasis m q {g₀, g₁} from
      rfl, map_add, map_smul, LinearMapClass.map_smul_of_tower, Finsupp.add_apply,
      Finsupp.smul_apply, Finsupp.smul_apply, Module.Basis.repr_self, Module.Basis.repr_self,
      Finsupp.single_eq_of_ne hpair_ne.symm, Finsupp.single_eq_same, smul_zero, zero_add] at hr
    have h1 := congrArg ((2 / 3 : ℝ) • ·) hr
    rw [smul_smul, show (2 : ℝ) / 3 * (3 / 2) = 1 by norm_num, one_smul, smul_zero] at h1
    exact one_ne_zero h1
  exact ⟨f, ω, hω_mem, hneq, fun hmem ↦ hneq (by rw [hIω] at hmem ⊢; exact
    (mem_functionalForms_iff (by omega) (f • ω)).mp hmem)⟩
end InteriorEulerFiltration
end Papers.arxiv_2512_24931
