module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiqiang Li, Shaobin Tan, Qing Wang,
   "Whittaker modules over the loop Virasoro algebra", arXiv:2509.24574,
   https://arxiv.org/abs/2509.24574. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_24574.LoopVirasoroSetup
public import Papers.arxiv_2509_24574.Section3PBW

/-!
# Reducibility and Support Vanishing for Loop Virasoro Whittaker Modules (Section 5)

Formalization of **Proposition 5.2** (`.tex:1151`) and **Proposition 5.3** (`.tex:1162`) of:

* Zhiqiang Li, Shaobin Tan, Qing Wang, *Whittaker modules over the loop Virasoro algebra*,
  `arXiv:2509.24574v1`,

under standard Lean axioms:

1. `isReducible_LGe_of_mem_expPolySubmodule` (**Proposition 5.2**, `.tex:1151`): if
   $\phi_{2N-1}, \phi_{2N} \in \mathcal{E}$, then $W(\mathfrak{L}_{\ge N}, \phi)$ is reducible.
2. `lthAt_neg_eq_zero_of_mem_whittakerSpace_LGe` (**Proposition 5.3**, `.tex:1162`):
   every PBW basis vector in the support of a Whittaker vector in $W(\mathfrak{L}_{\ge N}, \phi)$
   has $\mathrm{lth}_j = 0$ for all $j < 0$.
-/

public section

namespace Papers.arxiv_2509_24574

open TauCeti.UniversalEnvelopingAlgebra
open scoped LaurentPolynomial

/-! ### 1. Centrality, Shifted Operators, and PBW Helpers -/

private noncomputable abbrev virMono (N : ℕ) (u : List (PBWMode (LtIntDeg N))) :
    UniversalEnvelopingAlgebra ℂ LoopVirasoro :=
  pbwMonomial ℂ LoopVirasoro (fun i ↦ (LGeComplBasis N i : LoopVirasoro)) u

private noncomputable abbrev virSpanLt {N : ℕ} (φ : WhittakerFunction (LGe N)) (k : ℕ) :
    Submodule ℂ (UniversalWhittakerModule (LGe N) φ) :=
  pbwSpanLt (LGe N) φ (isCompl_LGeComplSubmodule_LGe N) (LGeComplBasis N) (LGeBasis N) k

section
attribute [local instance 100] LieRing.ofAssociativeRing
private lemma uea_ι_mul_sub_mul_ι_props {L : Type*} [LieRing L] [LieAlgebra ℂ L] (x y : L) :
    UniversalEnvelopingAlgebra.ι ℂ x * UniversalEnvelopingAlgebra.ι ℂ y -
      UniversalEnvelopingAlgebra.ι ℂ y * UniversalEnvelopingAlgebra.ι ℂ x =
      UniversalEnvelopingAlgebra.ι ℂ ⁅x, y⁆ := by
  rw [LieHom.map_lie, LieRing.of_associative_ring_bracket]
end

private lemma ι_virCLoop_mul_eq (k : ℤ) (u : UniversalEnvelopingAlgebra ℂ LoopVirasoro) :
    UniversalEnvelopingAlgebra.ι ℂ (virCLoop k) * u =
      u * UniversalEnvelopingAlgebra.ι ℂ (virCLoop k) := by
  induction u using induction_ι with
  | algebraMap c => exact (Algebra.commutes c _).symm
  | ι y =>
    have h := uea_ι_mul_sub_mul_ι_props (virCLoop k) y
    rw [lie_virCLoop_left, map_zero] at h
    exact sub_eq_zero.mp h
  | add u₁ u₂ ih₁ ih₂ => rw [mul_add, add_mul, ih₁, ih₂]
  | mul u₁ u₂ ih₁ ih₂ => rw [← mul_assoc, ih₁, mul_assoc, ih₂, mul_assoc]

lemma virCLoop_smul_eq {N : ℕ} (φ : WhittakerFunction (LGe N)) (k : ℤ)
    (v : UniversalWhittakerModule (LGe N) φ) :
    UniversalEnvelopingAlgebra.ι ℂ (virCLoop k) • v =
      φ.apply ⟨virCLoop k, virCLoop_mem_LGe N k⟩ • v := by
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  rw [← smul_whittakerGen, ← mul_smul, ι_virCLoop_mul_eq, mul_smul]
  have hact := whittakerGen_mem_whittakerSpace (LGe N) φ ⟨virCLoop k, virCLoop_mem_LGe N k⟩
  rw [TauCeti.UniversalEnvelopingAlgebra.asLieRingModule_bracket] at hact
  rw [hact, smul_comm]

/-- The shifted enveloping algebra operator $\iota(\mathrm{D}(m, k)) - \phi_m(t^k)$ for
$m \ge N$. -/
@[expose] noncomputable def LGeShiftedOp (N : ℕ) (φ : WhittakerFunction (LGe N))
    (m : ℤ) (hmN : (N : ℤ) ≤ m) (k : ℤ) : UniversalEnvelopingAlgebra ℂ LoopVirasoro :=
  UniversalEnvelopingAlgebra.ι ℂ (virDLoop m k) -
    algebraMap ℂ (UniversalEnvelopingAlgebra ℂ LoopVirasoro)
      (LGeModeFun N φ m hmN (LaurentPolynomial.T k))

theorem LGeShiftedOp_def (N : ℕ) (φ : WhittakerFunction (LGe N)) (m : ℤ) (hmN : (N : ℤ) ≤ m)
    (k : ℤ) :
    LGeShiftedOp N φ m hmN k =
      UniversalEnvelopingAlgebra.ι ℂ (virDLoop m k) -
        algebraMap ℂ (UniversalEnvelopingAlgebra ℂ LoopVirasoro)
          (LGeModeFun N φ m hmN (LaurentPolynomial.T k)) := rfl

lemma LGeShiftedOp_smul_whittakerGen {N : ℕ} (φ : WhittakerFunction (LGe N))
    {m : ℤ} (hmN : (N : ℤ) ≤ m) (k : ℤ) :
    LGeShiftedOp N φ m hmN k • whittakerGen (LGe N) φ = 0 := by
  have hact := whittakerGen_mem_whittakerSpace (LGe N) φ ⟨virDLoop m k, virDLoop_mem_LGe hmN k⟩
  rw [TauCeti.UniversalEnvelopingAlgebra.asLieRingModule_bracket] at hact
  rw [LGeShiftedOp_def, sub_smul, algebraMap_smul, LGeModeFun_T, hact, sub_self]

private lemma LGeShiftedOp_smul_eq_zero_of_mem_whittakerSpace {N : ℕ}
    (φ : WhittakerFunction (LGe N)) {m : ℤ} (hmN : (N : ℤ) ≤ m) (k : ℤ)
    {v : UniversalWhittakerModule (LGe N) φ}
    (hv : v ∈ whittakerSpace (LGe N) φ (UniversalWhittakerModule (LGe N) φ)) :
    LGeShiftedOp N φ m hmN k • v = 0 := by
  have hact := hv ⟨virDLoop m k, virDLoop_mem_LGe hmN k⟩
  rw [TauCeti.UniversalEnvelopingAlgebra.asLieRingModule_bracket] at hact
  rw [LGeShiftedOp_def, sub_smul, algebraMap_smul, LGeModeFun_T, hact, sub_self]

lemma LGe_whittaker_induction {N : ℕ} (φ : WhittakerFunction (LGe N))
    (v : UniversalWhittakerModule (LGe N) φ)
    (hd : ∀ (i : ℤ) (hi : (N : ℤ) ≤ i) (k : ℤ),
      ⁅virDLoop i k, v⁆ = φ.apply ⟨virDLoop i k, virDLoop_mem_LGe hi k⟩ • v) :
    v ∈ whittakerSpace (LGe N) φ (UniversalWhittakerModule (LGe N) φ) := by
  change ∀ x : LGe N, ⁅(x : LoopVirasoro), v⁆ = φ.apply x • v
  refine LGe_induction (fun x ↦ ⁅(x : LoopVirasoro), v⁆ = φ.apply x • v) (by simp)
    (fun k ↦ by rw [TauCeti.UniversalEnvelopingAlgebra.asLieRingModule_bracket, virCLoop_smul_eq])
    hd (fun x y hx hy ↦ by
      change ⁅(x : LoopVirasoro) + (y : LoopVirasoro), v⁆ = φ.apply (x + y) • v
      rw [add_lie, φ.apply_add, add_smul, hx, hy])
    (fun a x hx ↦ by rw [SetLike.val_smul, smul_lie, φ.apply_smul, mul_smul, hx])

lemma LGe_whittaker_of_shifted_eq_zero {N : ℕ} (φ : WhittakerFunction (LGe N))
    (v : UniversalWhittakerModule (LGe N) φ)
    (hshift : ∀ (m : ℤ) (hm : (N : ℤ) ≤ m) (k : ℤ), LGeShiftedOp N φ m hm k • v = 0) :
    v ∈ whittakerSpace (LGe N) φ (UniversalWhittakerModule (LGe N) φ) :=
  LGe_whittaker_induction φ v fun m hm k ↦ by
    have h := hshift m hm k
    rw [LGeShiftedOp_def, sub_smul, algebraMap_smul, LGeModeFun_T,
      ← TauCeti.UniversalEnvelopingAlgebra.asLieRingModule_bracket] at h
    exact sub_eq_zero.mp h

lemma basis_repr_sum_LGe {N : ℕ} (φ : WhittakerFunction (LGe N))
    (v : UniversalWhittakerModule (LGe N) φ) :
    v = ∑ α ∈ ((LGePBWBasis N φ).repr v).support,
      ((LGePBWBasis N φ).repr v α) • LGePBWBasis N φ α := by
  conv_lhs => rw [← (LGePBWBasis N φ).linearCombination_repr v, Finsupp.linearCombination_apply]
  rfl

lemma finsupp_sum_apply_LGe {ι α M : Type*} [AddCommMonoid M]
    (s : Finset ι) (f : ι → α →₀ M) (x : α) : (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha]

lemma mem_support_repr_span_LGe {N : ℕ} (φ : WhittakerFunction (LGe N))
    {P : (PBWMode (LtIntDeg N) →₀ ℕ) → Prop} {v : UniversalWhittakerModule (LGe N) φ}
    (hv : v ∈ Submodule.span ℂ {u | ∃ γ : PBWMode (LtIntDeg N) →₀ ℕ, P γ ∧ u = LGePBWBasis N φ γ})
    {β : PBWMode (LtIntDeg N) →₀ ℕ} (hβ : β ∈ ((LGePBWBasis N φ).repr v).support) :
    P β := by
  revert hβ
  refine Submodule.span_induction
    (p := fun u _ ↦ β ∈ ((LGePBWBasis N φ).repr u).support → P β) ?_ (by simp)
    (fun v₁ v₂ _ _ ih₁ ih₂ h ↦ by
      rw [map_add] at h
      rcases Finset.mem_union.mp (Finsupp.support_add h) with h1 | h2
      · exact ih₁ h1
      · exact ih₂ h2)
    (fun c v₁ _ ih h ↦ by rw [map_smul] at h; exact ih (Finsupp.support_smul h)) hv
  rintro _ ⟨γ, hγ, rfl⟩ h
  simp only [(LGePBWBasis N φ).repr_self, Finsupp.support_single, ne_eq, one_ne_zero,
    not_false_eq_true, Finset.mem_singleton] at h
  rwa [h]

private lemma mem_support_repr_of_mem_pbwSpanLt_LGe {N : ℕ} (φ : WhittakerFunction (LGe N))
    {k : ℕ} {v : UniversalWhittakerModule (LGe N) φ} (hv : v ∈ virSpanLt φ k)
    {β : PBWMode (LtIntDeg N) →₀ ℕ} (hβ : β ∈ ((LGePBWBasis N φ).repr v).support) :
    lth β < k := by
  revert hβ
  refine pbwSpanLt_induction (LGe N) φ (isCompl_LGeComplSubmodule_LGe N) (LGeComplBasis N)
    (LGeBasis N) (p := fun u ↦ β ∈ ((LGePBWBasis N φ).repr u).support → lth β < k) ?_ (by simp)
    (fun v₁ v₂ ih₁ ih₂ h ↦ by
      rw [LinearEquiv.map_add] at h
      rcases Finset.mem_union.mp (Finsupp.support_add h) with h1 | h2
      · exact ih₁ h1
      · exact ih₂ h2)
    (fun s v₁ ih h ↦ by rw [LinearEquiv.map_smul] at h; exact ih (Finsupp.support_smul h)) hv
  intro γ hγ h; rw [pbwBasisVec_LGe_eq] at h
  simp only [(LGePBWBasis N φ).repr_self, Finsupp.support_single, ne_eq, one_ne_zero,
    not_false_eq_true, Finset.mem_singleton] at h
  rwa [h]

lemma pbwMonomial_sorted_eq_LGePBWBasis {N : ℕ} (φ : WhittakerFunction (LGe N))
    {u : List (PBWMode (LtIntDeg N))} (hp : u.Pairwise (· ≤ ·)) :
    pbwMonomial ℂ LoopVirasoro (fun i ↦ (LGeComplBasis N i : LoopVirasoro)) u •
        whittakerGen (LGe N) φ =
      LGePBWBasis N φ (Multiset.toFinsupp (u : Multiset (PBWMode (LtIntDeg N)))) := by
  let β := Multiset.toFinsupp (u : Multiset (PBWMode (LtIntDeg N)))
  have hperm : (β.toMultiset.sort (· ≤ ·)).Perm u := by
    dsimp only [β]; rw [Multiset.toFinsupp_toMultiset]
    exact Multiset.coe_eq_coe.mp (Multiset.sort_eq _ (· ≤ ·))
  rw [LGePBWBasis_apply, List.Perm.eq_of_pairwise (fun _ _ _ _ ↦ le_antisymm)
    (Multiset.pairwise_sort _ _) hp hperm]

private lemma list_count_eq_sum_ite_LGe {α : Type*} [DecidableEq α] (l : List α) (p : α) :
    (∑ j : Fin l.length, if l.get j = p then (1 : ℂ) else 0) = (l.count p : ℂ) := by
  induction l with
  | nil => simp
  | cons a tl ihl =>
    change (∑ j : Fin (tl.length + 1), if (a :: tl).get j = p then (1 : ℂ) else 0) = _
    rw [Fin.sum_univ_succ]; simp only [List.get_eq_getElem] at ihl
    simp only [List.get_eq_getElem, Fin.val_zero, Fin.val_succ, List.getElem_cons_zero,
      List.getElem_cons_succ, List.count_cons, beq_iff_eq]; rw [ihl]
    by_cases hap : a = p <;> simp [hap, add_comm]

lemma whittakerGen_LGe_ne_zero (N : ℕ) (φ : WhittakerFunction (LGe N)) :
    whittakerGen (LGe N) φ ≠ 0 := by
  rw [← LGePBWBasis_zero N φ]; exact (LGePBWBasis N φ).ne_zero 0

private lemma lgeSpanLt_mono {N : ℕ} (φ : WhittakerFunction (LGe N)) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    virSpanLt φ k₁ ≤ virSpanLt φ k₂ :=
  pbwSpanLt_mono (LGe N) φ (isCompl_LGeComplSubmodule_LGe N) (LGeComplBasis N) (LGeBasis N) hk

private lemma pbwMonomial_mem_pbwSpanLt_succ {N : ℕ} (φ : WhittakerFunction (LGe N))
    (u : List (PBWMode (LtIntDeg N))) :
    virMono N u • whittakerGen (LGe N) φ ∈ virSpanLt φ (u.length + 1) := by
  obtain ⟨err, herr, hu⟩ := pbwMonomial_smul_eq_pbwBasisVec_add_pbwSpanLt (LGe N) φ
    (isCompl_LGeComplSubmodule_LGe N) (LGeComplBasis N) (LGeBasis N) u
  rw [hu]
  exact Submodule.add_mem _ (pbwBasisVec_mem_pbwSpanLt _ φ _ _ _ (by
    rw [@lth_toFinsupp_coe (LtIntDeg N) (@LinearOrder.toDecidableEq (LtIntDeg N) _) u]; omega))
    (lgeSpanLt_mono φ (by omega) herr)

/-! ### 2. Proposition 5.2 -/

/-- **Proposition 5.2**: if $\phi_{2N-1}, \phi_{2N} \in \mathcal{E}$, then the universal
Whittaker module $W(\mathfrak{L}_{\ge N}, \phi)$ is reducible. -/
theorem isReducible_LGe_of_mem_expPolySubmodule {N : ℕ} (hN : 1 ≤ N)
    (φ : WhittakerFunction (LGe N))
    (h1 : LGeModeFun N φ (2 * (N : ℤ) - 1) (by omega) ∈ expPolySubmodule)
    (h2 : LGeModeFun N φ (2 * (N : ℤ)) (by omega) ∈ expPolySubmodule) :
    ¬ LieModule.IsIrreducible ℂ LoopVirasoro (UniversalWhittakerModule (LGe N) φ) := by
  obtain ⟨P, hdeg, hP₁, hP₂⟩ := exists_poly_mem_laurentAnn_inter h1 h2
  have hP_ne : P ≠ 0 := fun h ↦ by simp [h] at hdeg
  let r₀ : LtIntDeg N := ⟨(N : ℤ) - 1, by omega⟩
  have hmode_eq : ∀ {a b : ℤ} (ha : (N : ℤ) ≤ a) (hb : (N : ℤ) ≤ b),
      a = b → LGeModeFun N φ a ha = LGeModeFun N φ b hb := by rintro a b ha hb rfl; rfl
  refine isReducible_of_whittakerVector_mode_poly (LGe N) φ (isCompl_LGeComplSubmodule_LGe N)
    (LGeComplBasis N) (LGeBasis N) r₀ P.natDegree hdeg (fun j ↦ P.coeff j)
    (Polynomial.leadingCoeff_ne_zero.mpr hP_ne) ?_
  let u : UniversalWhittakerModule (LGe N) φ :=
    ∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j •
      (UniversalEnvelopingAlgebra.ι ℂ (LGeComplBasis N ⟨r₀, (j : ℤ)⟩ : LoopVirasoro) •
        whittakerGen (LGe N) φ)
  refine LGe_whittaker_of_shifted_eq_zero φ u fun i hiN k ↦ ?_
  have h0_term : LGeShiftedOp N φ i hiN k • whittakerGen (LGe N) φ = 0 :=
    LGeShiftedOp_smul_whittakerGen φ hiN k
  dsimp only [u]; rw [Finset.smul_sum]
  have hterm_j : ∀ j ∈ Finset.range (P.natDegree + 1),
      LGeShiftedOp N φ i hiN k • (P.coeff j •
        (UniversalEnvelopingAlgebra.ι ℂ (LGeComplBasis N ⟨r₀, (j : ℤ)⟩ : LoopVirasoro) •
          whittakerGen (LGe N) φ)) =
        (P.coeff j * (((N : ℤ) - 1 - i : ℂ) *
          LGeModeFun N φ (i + ((N : ℤ) - 1)) (by omega)
            (LaurentPolynomial.T (k + (j : ℤ))))) • whittakerGen (LGe N) φ := fun j _ ↦ by
    let d_sum : ℤ := i + ((N : ℤ) - 1)
    have hact := whittakerGen_mem_whittakerSpace (LGe N) φ
      ⟨virDLoop d_sum (k + (j : ℤ)), virDLoop_mem_LGe (by dsimp [d_sum]; omega) _⟩
    rw [TauCeti.UniversalEnvelopingAlgebra.asLieRingModule_bracket] at hact
    rw [smul_comm, ← mul_smul, coe_LGeComplBasis, LGeShiftedOp_def, sub_algebraMap_mul_ι,
      add_smul, mul_smul]
    change P.coeff j •
      (UniversalEnvelopingAlgebra.ι ℂ (virDLoop ((N : ℤ) - 1) (j : ℤ)) •
          (LGeShiftedOp N φ i hiN k • whittakerGen (LGe N) φ) +
        UniversalEnvelopingAlgebra.ι ℂ
          ⁅virDLoop i k, virDLoop ((N : ℤ) - 1) (j : ℤ)⁆ • whittakerGen (LGe N) φ) = _
    rw [h0_term, smul_zero, zero_add, lie_virDLoop,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), zero_smul, add_zero,
      map_smul (UniversalEnvelopingAlgebra.ι ℂ), smul_assoc, hact, LGeModeFun_T,
      smul_smul, smul_smul]
    congr 1; push_cast; ring
  rw [Finset.sum_congr rfl hterm_j, ← Finset.sum_smul]
  have hP_toL : Polynomial.toLaurent P =
      ∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j • LaurentPolynomial.T (j : ℤ) := by
    conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow P]
    rw [map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Polynomial.C_mul_X_pow_eq_monomial, Polynomial.toLaurent_C_mul_T,
      LaurentPolynomial.C_eq_algebraMap, Algebra.smul_def]
  have hact_P : (laurentAct (Polynomial.toLaurent P)
      (LGeModeFun N φ (i + ((N : ℤ) - 1)) (by omega))) (LaurentPolynomial.T k) = 0 := by
    by_cases hi1 : i = (N : ℤ)
    · rw [hmode_eq (by omega) (by omega) (by omega : i + ((N : ℤ) - 1) = 2 * (N : ℤ) - 1),
        mem_laurentAnn_iff.mp hP₁, LinearMap.zero_apply]
    · by_cases hi2 : i = (N : ℤ) + 1
      · rw [hmode_eq (by omega) (by omega) (by omega : i + ((N : ℤ) - 1) = 2 * (N : ℤ)),
          mem_laurentAnn_iff.mp hP₂, LinearMap.zero_apply]
      · rw [LGeModeFun_eq_zero_of_ge_two_mul_add_one hN φ (by omega), laurentAct_map_zero,
          LinearMap.zero_apply]
  have hsum0 : (∑ j ∈ Finset.range (P.natDegree + 1),
      P.coeff j * (((N : ℤ) - 1 - i : ℂ) *
        LGeModeFun N φ (i + ((N : ℤ) - 1)) (by omega)
          (LaurentPolynomial.T (k + (j : ℤ))))) = 0 := by
    calc _ = ((N : ℤ) - 1 - i : ℂ) *
        (laurentAct (Polynomial.toLaurent P)
          (LGeModeFun N φ (i + ((N : ℤ) - 1)) (by omega))) (LaurentPolynomial.T k) := by
          rw [hP_toL]
          induction Finset.range (P.natDegree + 1) using Finset.induction_on with
          | empty => simp
          | insert j s hj ihs =>
            rw [Finset.sum_insert hj, Finset.sum_insert hj, laurentAct_add, laurentAct_smul,
              LinearMap.add_apply, LinearMap.smul_apply, laurentAct_T_apply_T, smul_eq_mul, ihs]
            ring
      _ = 0 := by rw [hact_P, mul_zero]
  rw [hsum0, zero_smul]

/-! ### 3. Proposition 5.3 -/

private lemma ι_virDLoop_smul_pbwMonomial_of_nonneg {N : ℕ} (hN : 1 ≤ N)
    (φ : WhittakerFunction (LGe N)) {d : ℤ} (hdN : (N : ℤ) ≤ d) (l : ℤ)
    (u : List (PBWMode (LtIntDeg N))) (hu : ∀ x ∈ u, 0 ≤ x.deg.1) :
    UniversalEnvelopingAlgebra.ι ℂ (virDLoop d l) • (virMono N u • whittakerGen (LGe N) φ) ∈
      Submodule.span ℂ {v | ∃ u' : List (PBWMode (LtIntDeg N)), u'.Sublist u ∧
        v = virMono N u' • whittakerGen (LGe N) φ} := by
  induction u generalizing d l with
  | nil =>
    have hact := whittakerGen_mem_whittakerSpace (LGe N) φ ⟨virDLoop d l, virDLoop_mem_LGe hdN l⟩
    rw [TauCeti.UniversalEnvelopingAlgebra.asLieRingModule_bracket] at hact
    dsimp only [virMono]
    rw [pbwMonomial_nil, one_smul, hact]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨[], List.Sublist.slnil, by simp⟩)
  | cons x xs ih =>
    have hx0 : 0 ≤ x.deg.1 := hu x (List.mem_cons_self ..)
    have hxs0 : ∀ z ∈ xs, 0 ≤ z.deg.1 := fun z hz ↦ hu z (List.mem_cons_of_mem x hz)
    have hcomm :
        UniversalEnvelopingAlgebra.ι ℂ (virDLoop d l) *
          UniversalEnvelopingAlgebra.ι ℂ (LGeComplBasis N x : LoopVirasoro) =
        UniversalEnvelopingAlgebra.ι ℂ (LGeComplBasis N x : LoopVirasoro) *
          UniversalEnvelopingAlgebra.ι ℂ (virDLoop d l) +
        ((x.deg.1 - d : ℤ) : ℂ) • UniversalEnvelopingAlgebra.ι ℂ
          (virDLoop (d + x.deg.1) (l + x.mode)) := by
      have hlie := uea_ι_mul_sub_mul_ι_props (virDLoop d l) (LGeComplBasis N x : LoopVirasoro)
      conv at hlie =>
        rhs; rw [coe_LGeComplBasis, lie_virDLoop,
          ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), zero_smul, add_zero,
          map_smul (UniversalEnvelopingAlgebra.ι ℂ)]
      rw [add_comm]; exact sub_eq_iff_eq_add.mp hlie
    simp only [pbwMonomial_cons]
    rw [← mul_smul, ← mul_assoc, hcomm, add_mul, add_smul,
      mul_assoc (UniversalEnvelopingAlgebra.ι ℂ (LGeComplBasis N x : LoopVirasoro)),
      mul_smul, mul_smul, smul_mul_assoc, smul_smul]
    refine Submodule.add_mem _ ?_ ?_
    · rw [mul_smul]
      refine Submodule.span_induction (p := fun v _ ↦
          UniversalEnvelopingAlgebra.ι ℂ (LGeComplBasis N x : LoopVirasoro) • v ∈ _) ?_ (by simp)
        (fun v₁ v₂ _ _ hv₁ hv₂ ↦ by rw [smul_add]; exact Submodule.add_mem _ hv₁ hv₂)
        (fun c v₁ _ hv₁ ↦ by rw [smul_comm]; exact Submodule.smul_mem _ c hv₁) (ih hdN l hxs0)
      rintro _ ⟨u', hu', rfl⟩
      rw [← mul_smul,
        ← pbwMonomial_cons ℂ LoopVirasoro (fun i ↦ (LGeComplBasis N i : LoopVirasoro))]
      exact Submodule.subset_span ⟨x :: u', List.Sublist.cons_cons x hu', rfl⟩
    · rw [smul_assoc, mul_smul]
      refine Submodule.smul_mem _ ((x.deg.1 - d : ℤ) : ℂ) (Submodule.span_mono ?_
        (ih (by omega : (N : ℤ) ≤ d + x.deg.1) (l + x.mode) hxs0))
      rintro v ⟨u', hu', rfl⟩; exact ⟨u', List.Sublist.cons x hu', rfl⟩

private lemma LGeShiftedOp_smul_LGePBWBasis_of_nonneg {N : ℕ} (hN : 1 ≤ N)
    (φ : WhittakerFunction (LGe N)) {d : ℤ} (hdN : (N : ℤ) ≤ d) (l : ℤ)
    {α β : PBWMode (LtIntDeg N) →₀ ℕ} (hnonneg : ∀ p ∈ α.support, 0 ≤ p.deg.1)
    (hβ : β ∈ ((LGePBWBasis N φ).repr (LGeShiftedOp N φ d hdN l • LGePBWBasis N φ α)).support) :
    modeSet β ⊆ modeSet α := by
  let w := α.toMultiset.sort (· ≤ ·)
  have hw_pair : w.Pairwise (· ≤ ·) := Multiset.pairwise_sort _ (· ≤ ·)
  have hw_nonneg : ∀ x ∈ w, 0 ≤ x.deg.1 :=
    fun x hx ↦ hnonneg x ((Finsupp.mem_toMultiset _ _).mp ((Multiset.mem_sort _).mp hx))
  have hmem : LGeShiftedOp N φ d hdN l • LGePBWBasis N φ α ∈
      Submodule.span ℂ {u | ∃ γ : PBWMode (LtIntDeg N) →₀ ℕ,
        γ ≤ α ∧ u = LGePBWBasis N φ γ} := by
    rw [LGeShiftedOp_def, LGePBWBasis_apply, sub_smul, algebraMap_smul]
    refine Submodule.sub_mem _ ?_ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨α, le_rfl, ?_⟩))
    · refine Submodule.span_mono ?_ (ι_virDLoop_smul_pbwMonomial_of_nonneg hN φ hdN l w hw_nonneg)
      rintro _ ⟨u', hu', rfl⟩
      rw [pbwMonomial_sorted_eq_LGePBWBasis φ (hw_pair.sublist hu')]
      refine ⟨Multiset.toFinsupp (u' : Multiset (PBWMode (LtIntDeg N))), ?_, rfl⟩
      have h1 := toFinsupp_coe_le_of_sublist hu'
      have h2 : Multiset.toFinsupp (w : Multiset (PBWMode (LtIntDeg N))) = α := by
        dsimp only [w]; rw [Multiset.sort_eq, Finsupp.toMultiset_toFinsupp]
      rwa [h2] at h1
    · rw [LGePBWBasis_apply]
  exact modeSet_subset_of_le (mem_support_repr_span_LGe φ hmem hβ)

private lemma LGeShiftedOp_smul_pbwMonomial_mem_pbwSpanLt_succ {N : ℕ}
    (φ : WhittakerFunction (LGe N)) :
    ∀ (n : ℕ) {m : ℤ} (hmN : (N : ℤ) ≤ m) (k : ℤ) (u : List (PBWMode (LtIntDeg N))),
      u.length ≤ n →
      LGeShiftedOp N φ m hmN k • (virMono N u • whittakerGen (LGe N) φ) ∈
        virSpanLt φ (u.length + 1) := by
  intro n; induction n with
  | zero =>
    intro m hmN k u hu
    obtain rfl := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hu)
    dsimp only [virMono]
    rw [pbwMonomial_nil, one_smul, LGeShiftedOp_smul_whittakerGen]; exact Submodule.zero_mem _
  | succ n ih =>
    intro m hmN k u hu
    have hleib := shifted_smul_pbwMonomial (LGe N) φ
      (fun i ↦ (LGeComplBasis N i : LoopVirasoro)) (virDLoop_mem_LGe hmN k) u
    rw [← LGeModeFun_T N φ m hmN k] at hleib
    change LGeShiftedOp N φ m hmN k • _ = _ at hleib; rw [hleib]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    let y : PBWMode (LtIntDeg N) := u.get j
    have htake : (u.take j).length = j.1 := List.length_take_of_le (Nat.le_of_lt j.2)
    have hdrop : (u.drop (j + 1)).length = u.length - (j.1 + 1) := List.length_drop
    rw [coe_LGeComplBasis, lie_virDLoop, map_add (UniversalEnvelopingAlgebra.ι ℂ),
      map_smul (UniversalEnvelopingAlgebra.ι ℂ), map_smul (UniversalEnvelopingAlgebra.ι ℂ),
      add_smul, smul_add, smul_assoc, smul_assoc,
      smul_comm (virMono N (u.take j)) ((y.deg.1 - m : ℤ) : ℂ),
      smul_comm (virMono N (u.take j))
        (if m + y.deg.1 = 0 then (((m : ℂ) ^ 3 - (m : ℂ)) / 12) else 0)]
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ ?_)
    · let u'' : List (PBWMode (LtIntDeg N)) := u.take j ++ u.drop (j + 1)
      have hu''_len : u''.length = u.length - 1 := by
        simp only [u'', List.length_append, htake, hdrop]; omega
      by_cases hltN : m + y.deg.1 < (N : ℤ)
      · let y' : PBWMode (LtIntDeg N) := ⟨⟨m + y.deg.1, hltN⟩, k + y.mode⟩
        let u' : List (PBWMode (LtIntDeg N)) := u.take j ++ y' :: u.drop (j + 1)
        have hu'_len : u'.length = u.length := by
          simp only [u', List.length_append, List.length_cons, htake, hdrop]; omega
        have hD_eq : virDLoop (m + y.deg.1) (k + y.mode) =
            (LGeComplBasis N y' : LoopVirasoro) := (coe_LGeComplBasis N y').symm
        rw [hD_eq, ← mul_smul (UniversalEnvelopingAlgebra.ι ℂ _),
          ← pbwMonomial_cons ℂ LoopVirasoro (fun i ↦ (LGeComplBasis N i : LoopVirasoro)),
          ← mul_smul, ← pbwMonomial_append]
        exact lgeSpanLt_mono φ (by omega) (pbwMonomial_mem_pbwSpanLt_succ φ u')
      · have hgeN : (N : ℤ) ≤ m + y.deg.1 := not_lt.mp hltN
        let c_sc : ℂ := LGeModeFun N φ (m + y.deg.1) hgeN (LaurentPolynomial.T (k + y.mode))
        have hsplit : UniversalEnvelopingAlgebra.ι ℂ (virDLoop (m + y.deg.1) (k + y.mode)) =
            LGeShiftedOp N φ (m + y.deg.1) hgeN (k + y.mode) +
              algebraMap ℂ (UniversalEnvelopingAlgebra ℂ LoopVirasoro) c_sc :=
          (sub_add_cancel _ _).symm
        rw [hsplit, add_smul, smul_add, algebraMap_smul, smul_comm (virMono N (u.take j)) c_sc]
        refine Submodule.add_mem _ (lgeSpanLt_mono φ
            (by have := j.2; rw [htake, hdrop]; omega)
            (pbwMonomial_smul_mem_pbwSpanLt (LGe N) φ (isCompl_LGeComplSubmodule_LGe N)
              (LGeComplBasis N) (LGeBasis N) (u.take j)
              (ih hgeN (k + y.mode) (u.drop (j + 1)) (by rw [hdrop]; omega))))
          (Submodule.smul_mem _ c_sc ?_)
        rw [← mul_smul, ← pbwMonomial_append]
        exact lgeSpanLt_mono φ (by rw [hu''_len]; omega) (pbwMonomial_mem_pbwSpanLt_succ φ u'')
    · rw [virCLoop_smul_eq, smul_comm (virMono N (u.take j)), ← mul_smul, ← pbwMonomial_append]
      have hu''_len : (u.take j ++ u.drop (j + 1)).length + 1 ≤ u.length + 1 := by
        simp only [List.length_append, htake, hdrop]; omega
      exact Submodule.smul_mem _ _ (lgeSpanLt_mono φ hu''_len
        (pbwMonomial_mem_pbwSpanLt_succ φ (u.take j ++ u.drop (j + 1))))

private noncomputable def negLth {N : ℕ} (α : PBWMode (LtIntDeg N) →₀ ℕ) : ℕ :=
  α.sum fun p n ↦ @ite _ (p.deg.1 < 0) (Classical.propDecidable _) n 0

private lemma negLth_eq_zero_iff {N : ℕ} (α : PBWMode (LtIntDeg N) →₀ ℕ) :
    negLth α = 0 ↔ ∀ p ∈ α.support, 0 ≤ p.deg.1 := by
  classical
  simp only [negLth, Finsupp.sum, Finset.sum_eq_zero_iff, Finsupp.mem_support_iff]
  constructor
  · intro h p hp; by_contra hlt; push Not at hlt
    have := h p hp; simp only [hlt, ↓reduceIte] at this; exact hp this
  · intro h p hp; simp only [not_lt.mpr (h p hp), ↓reduceIte]

private lemma lthAt_le_negLth {N : ℕ} (α : PBWMode (LtIntDeg N) →₀ ℕ) {j : ℤ}
    (hj : j < (N : ℤ)) (hj_neg : j < 0) :
    lthAt α ⟨j, hj⟩ ≤ negLth α := by
  classical
  simp only [lthAt_def, negLth, Finsupp.sum]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  split_ifs with h1 h2
  · exact le_rfl
  · exfalso; have : p.deg.1 = j := congrArg Subtype.val h1; omega
  · exact Nat.zero_le _
  · exact le_rfl

private lemma repr_virSpanLt_eq_zero {N : ℕ} (φ : WhittakerFunction (LGe N))
    {k : ℕ} {γ : PBWMode (LtIntDeg N) →₀ ℕ} (hγ : k ≤ lth γ)
    {u : UniversalWhittakerModule (LGe N) φ} (hu : u ∈ virSpanLt φ k) :
    ((LGePBWBasis N φ).repr u) γ = 0 :=
  Finsupp.notMem_support_iff.mp fun h ↦ by
    have := mem_support_repr_of_mem_pbwSpanLt_LGe φ hu h; omega

private lemma toFinsupp_take_cons_drop_eq {R : Type*} [LinearOrder R]
    (β : PBWMode R →₀ ℕ) (i : Fin (β.toMultiset.sort (· ≤ ·)).length) (y' : PBWMode R) :
    let w := β.toMultiset.sort (· ≤ ·)
    Multiset.toFinsupp ((w.take i ++ y' :: w.drop (i + 1) : List (PBWMode R)) :
      Multiset (PBWMode R)) =
      β - Finsupp.single (w.get i) 1 + Finsupp.single y' 1 := by
  intro w
  have hms : ((w.take i ++ y' :: w.drop (i + 1) : List (PBWMode R)) : Multiset (PBWMode R)) =
      y' ::ₘ ((w.take i ++ w.drop (i + 1) : List (PBWMode R)) : Multiset (PBWMode R)) :=
    Multiset.coe_eq_coe.mpr (by simp [List.perm_middle])
  rw [hms, ← Multiset.singleton_add, map_add, Multiset.toFinsupp_singleton,
    toFinsupp_sort_take_append_drop β i, add_comm]

private lemma pbwMonomial_replace_mode_eq {N : ℕ} (φ : WhittakerFunction (LGe N))
    (β : PBWMode (LtIntDeg N) →₀ ℕ) (i : Fin (β.toMultiset.sort (· ≤ ·)).length)
    (y' : PBWMode (LtIntDeg N)) :
    let w := β.toMultiset.sort (· ≤ ·)
    ∃ err ∈ virSpanLt φ (lth β),
      virMono N (w.take i ++ y' :: w.drop (i + 1)) • whittakerGen (LGe N) φ =
        LGePBWBasis N φ (β - Finsupp.single (w.get i) 1 + Finsupp.single y' 1) + err := by
  intro w
  let w' := w.take i ++ y' :: w.drop (i + 1)
  have hw_len : w.length = lth β := by
    change (β.toMultiset.sort (· ≤ ·)).length = β.degree
    rw [Multiset.length_sort, Finsupp.card_toMultiset_eq_degree]
  have htake : (w.take i).length = i.1 := List.length_take_of_le (Nat.le_of_lt i.2)
  have hdrop : (w.drop (i + 1)).length = w.length - (i.1 + 1) := List.length_drop
  have hi_lt : (i : ℕ) < w.length := i.2
  have hw'_len : w'.length = lth β := by
    change (w.take (i : ℕ) ++ y' :: w.drop ((i : ℕ) + 1)).length = lth β
    rw [List.length_append, List.length_cons, htake, hdrop]
    omega
  obtain ⟨err, herr, hw'_eq⟩ := pbwMonomial_smul_eq_pbwBasisVec_add_pbwSpanLt (LGe N) φ
    (isCompl_LGeComplSubmodule_LGe N) (LGeComplBasis N) (LGeBasis N) w'
  refine ⟨err, hw'_len ▸ herr, ?_⟩
  rw [hw'_eq, @toFinsupp_take_cons_drop_eq (LtIntDeg N) _ β i y', pbwBasisVec_LGe_eq]

private lemma lge_coord_i {N : ℕ} (φ : WhittakerFunction (LGe N)) (k : ℤ)
    {α₁ β : PBWMode (LtIntDeg N) →₀ ℕ} {p₀ : PBWMode (LtIntDeg N)}
    (hp₀_neg : p₀.deg.1 < 0) (hp₀_pos : 1 ≤ α₁ p₀) (hβ_lth : lth β ≤ lth α₁)
    (hk_α₁ : k + p₀.mode ∉ modeSet α₁) (hk_β : k + p₀.mode ∉ modeSet β)
    (i : Fin (β.toMultiset.sort (· ≤ ·)).length) :
    let q₀ : PBWMode (LtIntDeg N) := ⟨⟨(N : ℤ) + p₀.deg.1, by omega⟩, k + p₀.mode⟩
    let γ₀ := α₁ - Finsupp.single p₀ 1 + Finsupp.single q₀ 1
    let w := β.toMultiset.sort (· ≤ ·)
    ((LGePBWBasis N φ).repr (virMono N (w.take i) • (UniversalEnvelopingAlgebra.ι ℂ
        ⁅virDLoop (N : ℤ) k, (LGeComplBasis N (w.get i) : LoopVirasoro)⁆ •
      (virMono N (w.drop (i + 1)) • whittakerGen (LGe N) φ)))) γ₀ =
      if β = α₁ ∧ w.get i = p₀ then ((p₀.deg.1 - (N : ℤ) : ℤ) : ℂ) else 0 := by
  classical
  intro q₀ γ₀ w; let y := w.get i
  have hlth_γ₀ : lth γ₀ = lth α₁ := by
    have hsub := congrArg lth (tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hp₀_pos))
    simpa [γ₀, lth_add, lth_single] using hsub
  have hspan_γ₀ : ∀ {u : UniversalWhittakerModule (LGe N) φ},
      u ∈ virSpanLt φ (lth α₁) → ((LGePBWBasis N φ).repr u) γ₀ = 0 := fun hu ↦
    repr_virSpanLt_eq_zero φ (by omega) hu
  have htake : (w.take i).length = i.1 := List.length_take_of_le (Nat.le_of_lt i.2)
  have hdrop : (w.drop (i + 1)).length = w.length - (i.1 + 1) := List.length_drop
  have hw_len : w.length = lth β := by
    change (β.toMultiset.sort (· ≤ ·)).length = β.degree
    rw [Multiset.length_sort, Finsupp.card_toMultiset_eq_degree]
  have hi_lt : (i : ℕ) < w.length := i.2
  have hw''_lt : (w.take i ++ w.drop (i + 1)).length < lth α₁ := by
    simp only [List.length_append, htake, hdrop]; omega
  rw [coe_LGeComplBasis, lie_virDLoop, map_add (UniversalEnvelopingAlgebra.ι ℂ),
    map_smul (UniversalEnvelopingAlgebra.ι ℂ), map_smul (UniversalEnvelopingAlgebra.ι ℂ),
    add_smul, smul_add, smul_assoc, smul_assoc,
    smul_comm (virMono N (w.take i)) ((y.deg.1 - (N : ℤ) : ℤ) : ℂ),
    smul_comm (virMono N (w.take i))
      (if (N : ℤ) + y.deg.1 = 0 then ((((N : ℤ) : ℂ) ^ 3 - ((N : ℤ) : ℂ)) / 12) else 0),
    LinearEquiv.map_add, Finsupp.add_apply, LinearEquiv.map_smul, LinearEquiv.map_smul,
    Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul]
  have hcen0 : ((LGePBWBasis N φ).repr (virMono N (w.take i) •
      (UniversalEnvelopingAlgebra.ι ℂ (virCLoop (k + y.mode)) •
        (virMono N (w.drop (i + 1)) • whittakerGen (LGe N) φ)))) γ₀ = 0 := by
    rw [virCLoop_smul_eq, smul_comm (virMono N (w.take i)), ← mul_smul, ← pbwMonomial_append,
      LinearEquiv.map_smul, Finsupp.smul_apply, smul_eq_mul,
      hspan_γ₀ (lgeSpanLt_mono φ hw''_lt (pbwMonomial_mem_pbwSpanLt_succ φ _)), mul_zero]
  rw [hcen0, mul_zero, add_zero]
  by_cases hy0 : 0 ≤ y.deg.1
  · have hgeN : (N : ℤ) ≤ (N : ℤ) + y.deg.1 := by omega
    have hy_ne : ¬ (β = α₁ ∧ y = p₀) := fun h ↦ by rw [h.2] at hy0; omega
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hy_ne)]
    let c_sc : ℂ := LGeModeFun N φ ((N : ℤ) + y.deg.1) hgeN (LaurentPolynomial.T (k + y.mode))
    have hsplit : UniversalEnvelopingAlgebra.ι ℂ (virDLoop ((N : ℤ) + y.deg.1) (k + y.mode)) =
        LGeShiftedOp N φ ((N : ℤ) + y.deg.1) hgeN (k + y.mode) +
          algebraMap ℂ (UniversalEnvelopingAlgebra ℂ LoopVirasoro) c_sc := (sub_add_cancel _ _).symm
    have h1 : virMono N (w.take i) • (LGeShiftedOp N φ ((N : ℤ) + y.deg.1) hgeN (k + y.mode) •
          (virMono N (w.drop (i + 1)) • whittakerGen (LGe N) φ)) ∈ virSpanLt φ (lth α₁) :=
      lgeSpanLt_mono φ (by rw [htake, hdrop]; omega)
        (pbwMonomial_smul_mem_pbwSpanLt (LGe N) φ (isCompl_LGeComplSubmodule_LGe N)
          (LGeComplBasis N) (LGeBasis N) (w.take i)
          (LGeShiftedOp_smul_pbwMonomial_mem_pbwSpanLt_succ φ (w.drop (i + 1)).length hgeN
            (k + y.mode) (w.drop (i + 1)) le_rfl))
    have h2 : ((LGePBWBasis N φ).repr (virMono N (w.take i) •
        (c_sc • (virMono N (w.drop (i + 1)) • whittakerGen (LGe N) φ)))) γ₀ = 0 := by
      rw [smul_comm (virMono N (w.take i)), ← mul_smul, ← pbwMonomial_append]
      exact hspan_γ₀ (Submodule.smul_mem _ c_sc
        (lgeSpanLt_mono φ hw''_lt (pbwMonomial_mem_pbwSpanLt_succ φ _)))
    rw [hsplit, add_smul, smul_add, algebraMap_smul, LinearEquiv.map_add, Finsupp.add_apply,
      hspan_γ₀ h1, h2, add_zero, mul_zero]
  · let y' : PBWMode (LtIntDeg N) := ⟨⟨(N : ℤ) + y.deg.1, by omega⟩, k + y.mode⟩
    have hD_eq : virDLoop ((N : ℤ) + y.deg.1) (k + y.mode) =
        (LGeComplBasis N y' : LoopVirasoro) := (coe_LGeComplBasis N y').symm
    obtain ⟨err, herr_mem, hw'_eq⟩ := pbwMonomial_replace_mode_eq φ β i y'
    rw [hD_eq, ← mul_smul (UniversalEnvelopingAlgebra.ι ℂ _),
      ← pbwMonomial_cons ℂ LoopVirasoro (fun q ↦ (LGeComplBasis N q : LoopVirasoro)),
      ← mul_smul, ← pbwMonomial_append, hw'_eq, LinearEquiv.map_add, Finsupp.add_apply,
      hspan_γ₀ (lgeSpanLt_mono φ hβ_lth herr_mem), add_zero, (LGePBWBasis N φ).repr_self,
      Finsupp.single_apply]
    change ((y.deg.1 - (N : ℤ) : ℤ) : ℂ) *
        (if β - Finsupp.single y 1 + Finsupp.single y' 1 = γ₀ then 1 else 0) = _
    have heq_iff : (β - Finsupp.single y 1 + Finsupp.single y' 1 = γ₀) ↔ (β = α₁ ∧ y = p₀) := by
      constructor
      · intro heq
        have hnot1 : q₀ ∉ (α₁ - Finsupp.single p₀ 1).support := fun h ↦
          hk_α₁ (mem_modeSet_iff.mpr ⟨q₀.deg, Finsupp.support_tsub h⟩)
        have hq0_pos : γ₀ q₀ = 1 := by
          dsimp only [γ₀]
          rw [Finsupp.add_apply, Finsupp.notMem_support_iff.mp hnot1, zero_add,
            Finsupp.single_eq_same]
        have hnotβ : q₀ ∉ (β - Finsupp.single y 1).support := fun h ↦
          hk_β (mem_modeSet_iff.mpr ⟨q₀.deg, Finsupp.support_tsub h⟩)
        have hq0_lhs := congrArg (fun f : PBWMode (LtIntDeg N) →₀ ℕ ↦ f q₀) heq
        rw [hq0_pos, Finsupp.add_apply, Finsupp.notMem_support_iff.mp hnotβ, zero_add,
          Finsupp.single_apply] at hq0_lhs
        have hy'_eq : y' = q₀ := by
          by_contra hne'; simp only [hne', ↓reduceIte] at hq0_lhs; omega
        have hdeg : y'.deg.1 = q₀.deg.1 := congrArg (fun p ↦ p.deg.1) hy'_eq
        have hmode : y'.mode = q₀.mode := congrArg PBWMode.mode hy'_eq
        have hy_eq : y = p₀ := PBWMode.ext
          (Subtype.ext (by dsimp [y', q₀] at hdeg; omega)) (by dsimp [y', q₀] at hmode; omega)
        have hsub_eq : β - Finsupp.single p₀ 1 = α₁ - Finsupp.single p₀ 1 := by
          dsimp only [γ₀] at heq; rw [hy_eq, hy'_eq] at heq; exact add_right_cancel heq
        have hy_supp : y ∈ β.support :=
          (Finsupp.mem_toMultiset _ _).mp ((Multiset.mem_sort _).mp (List.get_mem w i))
        have hp₀_β : 1 ≤ β p₀ :=
          Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp (hy_eq ▸ hy_supp))
        have hβα := congrArg (· + Finsupp.single p₀ 1) hsub_eq
        rw [tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hp₀_β),
          tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hp₀_pos)] at hβα
        exact ⟨hβα, hy_eq⟩
      · rintro ⟨rfl, rfl⟩; rfl
    simp only [heq_iff]; split_ifs with hc
    · rw [hc.2, mul_one]
    · rw [mul_zero]

private lemma lgeShiftedOp_pbwBasis_coord {N : ℕ} (hN : 1 ≤ N)
    (φ : WhittakerFunction (LGe N)) (k : ℤ) {α₁ β : PBWMode (LtIntDeg N) →₀ ℕ}
    {p₀ : PBWMode (LtIntDeg N)} (hα₁_pos : 0 < negLth α₁) (hp₀_neg : p₀.deg.1 < 0)
    (hp₀_pos : 1 ≤ α₁ p₀) (hβ_lth : lth β ≤ lth α₁)
    (hk_α₁ : k + p₀.mode ∉ modeSet α₁) (hk_β : k + p₀.mode ∉ modeSet β) :
    let q₀ : PBWMode (LtIntDeg N) := ⟨⟨(N : ℤ) + p₀.deg.1, by omega⟩, k + p₀.mode⟩
    let γ₀ := α₁ - Finsupp.single p₀ 1 + Finsupp.single q₀ 1
    ((LGePBWBasis N φ).repr (LGeShiftedOp N φ (N : ℤ) le_rfl k • LGePBWBasis N φ β)) γ₀ =
      if β = α₁ then (α₁ p₀ : ℂ) * ((p₀.deg.1 - (N : ℤ) : ℤ) : ℂ) else 0 := by
  classical
  intro q₀ γ₀
  by_cases hneg0 : negLth β = 0
  · have hβ_ne : β ≠ α₁ := fun h ↦ by rw [h] at hneg0; omega
    have hkm_γ₀ : k + p₀.mode ∈ modeSet γ₀ := mem_modeSet_iff.mpr
      ⟨q₀.deg, Finsupp.mem_support_iff.mpr (by simp [γ₀, q₀])⟩
    have hnot_supp : γ₀ ∉ ((LGePBWBasis N φ).repr
        (LGeShiftedOp N φ (N : ℤ) le_rfl k • LGePBWBasis N φ β)).support := fun hmem ↦
      hk_β (LGeShiftedOp_smul_LGePBWBasis_of_nonneg hN φ le_rfl k
        ((negLth_eq_zero_iff β).mp hneg0) hmem hkm_γ₀)
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hβ_ne), Finsupp.notMem_support_iff.mp hnot_supp]
  · let w := β.toMultiset.sort (· ≤ ·)
    rw [LGePBWBasis_apply, LGeShiftedOp_def, LGeModeFun_T,
      shifted_smul_pbwMonomial (LGe N) φ (fun q ↦ (LGeComplBasis N q : LoopVirasoro))
        (virDLoop_mem_LGe le_rfl k) w,
      map_sum, finsupp_sum_apply_LGe,
      Finset.sum_congr rfl fun i _ ↦ lge_coord_i φ k hp₀_neg hp₀_pos hβ_lth hk_α₁ hk_β i]
    by_cases hβα : β = α₁
    · rcases hβα with rfl
      simp only [true_and, ↓reduceIte]
      calc (∑ x : Fin w.length, if w.get x = p₀ then ((p₀.deg.1 - (N : ℤ) : ℤ) : ℂ) else 0)
          = (∑ x : Fin w.length, if w.get x = p₀ then (1 : ℂ) else 0) *
              ((p₀.deg.1 - (N : ℤ) : ℤ) : ℂ) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> ring
        _ = (β p₀ : ℂ) * ((p₀.deg.1 - (N : ℤ) : ℤ) : ℂ) := by
            rw [list_count_eq_sum_ite_LGe]; congr 2; dsimp only [w]
            rw [← Multiset.coe_count, Multiset.sort_eq, Finsupp.count_toMultiset]
    · simp [hβα]

/-- **Proposition 5.3**: for every Whittaker vector $v \in W(\mathfrak{L}_{\ge N}, \phi)_\phi$
($N \ge 1$), every PBW basis element $\alpha$ in the support of $v$, and every $j < 0$,
$\mathrm{lth}_j(\alpha) = 0$. -/
theorem lthAt_neg_eq_zero_of_mem_whittakerSpace_LGe {N : ℕ} (hN : 1 ≤ N)
    (φ : WhittakerFunction (LGe N)) {v : UniversalWhittakerModule (LGe N) φ}
    (hv : v ∈ whittakerSpace (LGe N) φ (UniversalWhittakerModule (LGe N) φ))
    {α : PBWMode (LtIntDeg N) →₀ ℕ} (hα : α ∈ ((LGePBWBasis N φ).repr v).support)
    (j : ℤ) (hj : j < (N : ℤ)) (hj_neg : j < 0) :
    lthAt α ⟨j, hj⟩ = 0 := by
  classical
  by_contra hne
  let suppV := ((LGePBWBasis N φ).repr v).support
  let S_neg := suppV.filter (fun β ↦ 0 < negLth β)
  have hS_neg : S_neg.Nonempty := ⟨α, Finset.mem_filter.mpr
    ⟨hα, lt_of_lt_of_le (Nat.pos_of_ne_zero hne) (lthAt_le_negLth α hj hj_neg)⟩⟩
  obtain ⟨α₁, hα₁_mem, hα₁_max⟩ := Finset.exists_max_image S_neg lth hS_neg
  obtain ⟨hα₁_supp, hα₁_pos⟩ := Finset.mem_filter.mp hα₁_mem
  have hneg_ex : ∃ p₀ ∈ α₁.support, p₀.deg.1 < 0 := by
    by_contra hall; push Not at hall
    have := (negLth_eq_zero_iff α₁).mpr hall; omega
  obtain ⟨p₀, hp₀_supp, hp₀_neg⟩ := hneg_ex
  have hp₀_pos : 1 ≤ α₁ p₀ := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hp₀_supp)
  obtain ⟨k, hk_not⟩ := Infinite.exists_notMem_finset ((suppV.biUnion modeSet).image (· - p₀.mode))
  have hk_avoid : ∀ β ∈ suppV, k + p₀.mode ∉ modeSet β := fun β hβ hkm ↦ hk_not
    (Finset.mem_image.mpr ⟨k + p₀.mode, Finset.mem_biUnion.mpr ⟨β, hβ, hkm⟩, by ring⟩)
  let q₀ : PBWMode (LtIntDeg N) := ⟨⟨(N : ℤ) + p₀.deg.1, by omega⟩, k + p₀.mode⟩
  let γ₀ : PBWMode (LtIntDeg N) →₀ ℕ := α₁ - Finsupp.single p₀ 1 + Finsupp.single q₀ 1
  have hzero := LGeShiftedOp_smul_eq_zero_of_mem_whittakerSpace φ (m := (N : ℤ)) le_rfl k hv
  have hcoord := congrArg (fun u ↦ (LGePBWBasis N φ).repr u γ₀) hzero
  conv_lhs at hcoord => rw [basis_repr_sum_LGe φ v]
  rw [Finset.smul_sum, map_sum, finsupp_sum_apply_LGe, map_zero, Finsupp.zero_apply] at hcoord
  have hterm_val : ∀ β ∈ suppV,
      ((LGePBWBasis N φ).repr
        (LGeShiftedOp N φ (N : ℤ) le_rfl k •
          (((LGePBWBasis N φ).repr v β) • LGePBWBasis N φ β))) γ₀ =
      if β = α₁ then
        ((LGePBWBasis N φ).repr v α₁) * ((α₁ p₀ : ℂ) * ((p₀.deg.1 - (N : ℤ) : ℤ) : ℂ))
      else 0 := fun β hβ ↦ by
    rw [smul_comm, LinearEquiv.map_smul, Finsupp.smul_apply, smul_eq_mul]
    by_cases hneg0 : negLth β = 0
    · have hβ_ne : β ≠ α₁ := fun h ↦ by rw [h] at hneg0; omega
      have hnot_supp : γ₀ ∉ ((LGePBWBasis N φ).repr
          (LGeShiftedOp N φ (N : ℤ) le_rfl k • LGePBWBasis N φ β)).support := fun hmem ↦
        hk_avoid β hβ (LGeShiftedOp_smul_LGePBWBasis_of_nonneg hN φ le_rfl k
          ((negLth_eq_zero_iff β).mp hneg0) hmem
          (mem_modeSet_iff.mpr ⟨q₀.deg, Finsupp.mem_support_iff.mpr (by simp [γ₀, q₀])⟩))
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hβ_ne), Finsupp.notMem_support_iff.mp hnot_supp,
        mul_zero]
    · have hβ_lth : lth β ≤ lth α₁ :=
        hα₁_max β (Finset.mem_filter.mpr ⟨hβ, Nat.pos_of_ne_zero hneg0⟩)
      rw [lgeShiftedOp_pbwBasis_coord hN φ k hα₁_pos hp₀_neg hp₀_pos hβ_lth
        (hk_avoid α₁ hα₁_supp) (hk_avoid β hβ), mul_ite, mul_zero]
      split_ifs with hβα
      · subst hβα; rfl
      · rfl
  rw [Finset.sum_congr rfl hterm_val, Finset.sum_ite_eq' suppV α₁] at hcoord
  simp only [hα₁_supp, ↓reduceIte] at hcoord
  have hc1 : (LGePBWBasis N φ).repr v α₁ ≠ 0 := Finsupp.mem_support_iff.mp hα₁_supp
  have hc2 : ((α₁ p₀ : ℤ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : (α₁ p₀ : ℤ) ≠ 0)
  have hc3 : ((p₀.deg.1 - (N : ℤ) : ℤ) : ℂ) ≠ 0 := by
    exact_mod_cast (by omega : p₀.deg.1 - (N : ℤ) ≠ 0)
  exact mul_ne_zero hc1 (mul_ne_zero hc2 hc3) hcoord

end Papers.arxiv_2509_24574
