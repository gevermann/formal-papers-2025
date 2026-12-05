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

public import Papers.arxiv_2509_24574.Section3PBW

/-!
# Proposition 3.6: Action of $\mathrm{D}(N, k) - \psi_N(t^k)$ on PBW Basis Vectors

Formalization of **Proposition 3.6** of:

* Zhiqiang Li, Shaobin Tan, Qing Wang, *Whittaker modules over the loop Virasoro algebra*,
  `arXiv:2509.24574v1`.

## Main Results

* `mem_support_shifted_smul_gGePBWBasis_of_lthAt_negOne_eq_zero`: **Proposition 3.6(1)**,
  showing that if $\mathrm{lth}_{-1}(u) = 0$, every PBW basis element
  $v_n$ in the support of $(\mathrm{D}(N, k) - \psi_N(t^k)) \cdot u$ satisfies
  $\mathrm{lth}(v_n) < \mathrm{lth}(u)$, $\mathcal{D}_{\mathrm{set}}(v_n) \subseteq
  \mathcal{D}_{\mathrm{set}}(u)$, and $\mathcal{T}_{\mathrm{set}}(v_n) \subseteq
  \mathcal{T}_{\mathrm{set}}(u)$.
* `shifted_smul_gGePBWBasis_of_lthAt_negOne_pos`: **Proposition 3.6(2)(i)–(ii)**, showing that
  if $\mathrm{lth}_{-1}(u) > 0$, then
  $(\mathrm{D}(N, k) - \psi_N(t^k)) \cdot u \neq 0$ and identifying its leading degree-preserving
  terms $-l_{-1, n}(N + 1) v_n$.
* `modeSet_subset_of_lthAt_negOne_eq`: **Proposition 3.6(2)(iii) and Claim**, showing
  $\mathcal{T}_{\mathrm{set}}(w_n) \subseteq
  \mathcal{T}_{\mathrm{set}}(u)$ whenever $\mathrm{lth}_{-1}(w_n) = \mathrm{lth}_{-1}(u)$.
-/

public section

namespace Papers.arxiv_2509_24574

open TauCeti.UniversalEnvelopingAlgebra
open scoped LaurentPolynomial

attribute [local instance 100] LieRing.ofAssociativeRing

private lemma toFinsupp_cons_coe {R : Type*} [DecidableEq R] (z : PBWMode R)
    (zs : List (PBWMode R)) :
    Multiset.toFinsupp ((z :: zs : List (PBWMode R)) : Multiset (PBWMode R)) =
      Finsupp.single z 1 + Multiset.toFinsupp (zs : Multiset (PBWMode R)) := by
  ext p
  simp only [Multiset.toFinsupp_apply, Multiset.coe_count, List.count_cons,
    Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, beq_iff_eq]
  split_ifs <;> omega

/-! ### 1. Proposition 3.6(1) -/

/-- **Proposition 3.6(1)**: if $\mathrm{lth}_{-1}(u) = 0$, then every PBW
basis element $v_n$ in the support of $(\mathrm{D}(N, k) - \psi_N(t^k)) \cdot u$ satisfies
$\mathrm{lth}(v_n) < \mathrm{lth}(u)$, $\mathcal{D}_{\mathrm{set}}(v_n) \subseteq
\mathcal{D}_{\mathrm{set}}(u)$, and $\mathcal{T}_{\mathrm{set}}(v_n) \subseteq
\mathcal{T}_{\mathrm{set}}(u)$. -/
theorem mem_support_shifted_smul_gGePBWBasis_of_lthAt_negOne_eq_zero {N : ℕ} (hN : 1 ≤ N)
    (ψ : WhittakerFunction (gGe N)) (k : ℤ) {α : PBWMode (LtDeg N) →₀ ℕ}
    (hneg1 : lthAt α ⟨-1, by omega, by omega⟩ = 0)
    {β : PBWMode (LtDeg N) →₀ ℕ}
    (hβ : β ∈ ((gGePBWBasis N ψ).repr
      ((UniversalEnvelopingAlgebra.ι ℂ (D (N : ℤ) (by omega) k) -
          algebraMap ℂ (UniversalEnvelopingAlgebra ℂ LoopWitt)
            (gGeModeFun N ψ (N : ℤ) le_rfl (LaurentPolynomial.T k))) •
        gGePBWBasis N ψ α)).support) :
    lth β < lth α ∧ degSet β ⊆ degSet α ∧ modeSet β ⊆ modeSet α := by
  let w := α.toMultiset.sort (· ≤ ·)
  have hw_pair : w.Pairwise (· ≤ ·) := Multiset.pairwise_sort _ (· ≤ ·)
  have hw_len : w.length = lth α := by
    simp only [w, Multiset.length_sort, Finsupp.card_toMultiset_eq_degree, lth_def]
  have hw_nonneg : ∀ x ∈ w, 0 ≤ x.deg.1 := by
    intro x hx
    have hx_mem : x ∈ α.toMultiset := (Multiset.mem_sort (· ≤ ·)).mp hx
    have hx_supp : x ∈ α.support := (Finsupp.mem_toMultiset _ _).mp hx_mem
    have hdeg_mem : x.deg ∈ degSet α := mem_degSet_iff.mpr ⟨x.mode, hx_supp⟩
    by_contra hlt
    have hdeg_eq : x.deg = ⟨-1, by omega, by omega⟩ := by
      ext1; have := x.deg.2.1; dsimp; omega
    rw [hdeg_eq, ← lthAt_pos_iff_mem_degSet] at hdeg_mem
    omega
  let S_sub : Submodule ℂ (UniversalWhittakerModule (gGe N) ψ) :=
    Submodule.span ℂ {u | ∃ γ : PBWMode (LtDeg N) →₀ ℕ,
      (γ ≤ α ∧ lth γ < lth α) ∧ u = gGePBWBasis N ψ γ}
  have hmem_S :
      (UniversalEnvelopingAlgebra.ι ℂ (D (N : ℤ) (by omega) k) -
          algebraMap ℂ (UniversalEnvelopingAlgebra ℂ LoopWitt)
            (gGeModeFun N ψ (N : ℤ) le_rfl (LaurentPolynomial.T k))) •
        gGePBWBasis N ψ α ∈ S_sub := by
    rw [shifted_smul_gGePBWBasis_eq_sum ψ le_rfl k α]
    refine Submodule.sum_mem S_sub fun j _ ↦ ?_
    let y : PBWMode (LtDeg N) := w.get j
    have hy0 : 0 ≤ y.deg.1 := hw_nonneg y (List.get_mem w j)
    have hbr : ⁅D (N : ℤ) (by omega) k, (gLtBasis N y : LoopWitt)⁆ =
        ((y.deg.1 - (N : ℤ) : ℤ) : ℂ) •
          D ((N : ℤ) + y.deg.1) (by omega) (k + y.mode) := by
      rw [coe_gLtBasis, lie_D]
      have hge : -1 ≤ (N : ℤ) + y.deg.1 := by omega
      simp only [hge, ↓reduceDIte]
      rw [← Int.cast_smul_eq_zsmul ℂ]
    rw [hbr, map_smul, smul_assoc, smul_comm (pbwMonomial _ _ _ (w.take j))]
    refine Submodule.smul_mem S_sub ((y.deg.1 - (N : ℤ) : ℤ) : ℂ) ?_
    have hdrop_nonneg : ∀ z ∈ w.drop (j + 1), 0 ≤ z.deg.1 :=
      fun z hz ↦ hw_nonneg z (List.mem_of_mem_drop hz)
    have hdrop := ι_D_smul_pbwMonomial_of_nonneg ψ (by omega : (N : ℤ) ≤ (N : ℤ) + y.deg.1)
      (k + y.mode) (w.drop (j + 1)) hdrop_nonneg
    refine Submodule.span_induction (p := fun v _ ↦
        pbwMonomial ℂ LoopWitt (fun i ↦ (gLtBasis N i : LoopWitt)) (w.take j) • v ∈ S_sub)
      ?_ (by simp)
      (fun v₁ v₂ _ _ hv₁ hv₂ ↦ by rw [smul_add]; exact Submodule.add_mem S_sub hv₁ hv₂)
      (fun c v₁ _ hv₁ ↦ by rw [smul_comm]; exact Submodule.smul_mem S_sub c hv₁) hdrop
    rintro _ ⟨u', hu', rfl⟩
    rw [← mul_smul, ← pbwMonomial_append]
    have hsub_w : (w.take j ++ u').Sublist w := by
      have hw_split : w = w.take j ++ (w.get j :: w.drop (j + 1)) := by simp [w]
      conv_rhs => rw [hw_split]
      exact List.Sublist.append (List.Sublist.refl _) (List.Sublist.cons _ hu')
    rw [pbwMonomial_sublist_eq_gGePBWBasis ψ hw_pair hsub_w]
    let γ : PBWMode (LtDeg N) →₀ ℕ :=
      Multiset.toFinsupp
        ((w.take j ++ u' : List (PBWMode (LtDeg N))) : Multiset (PBWMode (LtDeg N)))
    have hγ_le : γ ≤ α := by
      have h1 := toFinsupp_coe_le_of_sublist hsub_w
      have h2 : Multiset.toFinsupp (w : Multiset (PBWMode (LtDeg N))) = α := by
        dsimp only [w]
        rw [Multiset.sort_eq, Finsupp.toMultiset_toFinsupp]
      rwa [h2] at h1
    have htake : (w.take j).length = j.1 := List.length_take_of_le (Nat.le_of_lt j.2)
    have hdrop_len : (w.drop (j + 1)).length = w.length - (j.1 + 1) := List.length_drop
    have hu'_len : u'.length ≤ w.length - (j.1 + 1) := hdrop_len ▸ hu'.length_le
    have hlen_app : (w.take j ++ u').length = j.1 + u'.length := by
      simp [List.length_append, htake]
    have hγ_lt : lth γ < lth α := by
      rw [lth_toFinsupp_coe, hlen_app, ← hw_len]
      have hj_lt : j.1 < w.length := j.2
      omega
    exact Submodule.subset_span ⟨γ, ⟨hγ_le, hγ_lt⟩, rfl⟩
  change _ ∈ Submodule.span ℂ _ at hmem_S
  have hβ_prop : β ≤ α ∧ lth β < lth α :=
    mem_support_repr_span_gGePBWBasis ψ (P := fun γ ↦ γ ≤ α ∧ lth γ < lth α) hmem_S hβ
  exact ⟨hβ_prop.2, degSet_subset_of_le hβ_prop.1, modeSet_subset_of_le hβ_prop.1⟩

/-! ### 2. Proposition 3.6(2)(i)–(ii) -/

/-- **Proposition 3.6(2)(i)–(ii)**: if $\mathrm{lth}_{-1}(u) > 0$, then
$(\mathrm{D}(N, k) - \psi_N(t^k)) \cdot u \neq 0$ for every $k \in \mathbb{Z}$; for each mode $r$
occurring at degree $-1$ in $u$ with multiplicity $l \ge 1$, the basis element obtained by
replacing one $\mathrm{D}(-1, r)$ factor with $\mathrm{D}(N - 1, k + r)$ appears with nonzero
coefficient $-l(N + 1)$, and every other basis element $v_n$ in the support has
$\mathrm{lth}(v_n) < \mathrm{lth}(u)$. -/
theorem shifted_smul_gGePBWBasis_of_lthAt_negOne_pos {N : ℕ} (hN : 1 ≤ N)
    (ψ : WhittakerFunction (gGe N)) (k : ℤ) {α : PBWMode (LtDeg N) →₀ ℕ}
    (hpos : 0 < lthAt α ⟨-1, by omega, by omega⟩) :
    let dNegOne : LtDeg N := ⟨-1, by omega, by omega⟩
    let dTop : LtDeg N := ⟨(N : ℤ) - 1, by omega, by omega⟩
    let act := (UniversalEnvelopingAlgebra.ι ℂ (D (N : ℤ) (by omega) k) -
        algebraMap ℂ (UniversalEnvelopingAlgebra ℂ LoopWitt)
          (gGeModeFun N ψ (N : ℤ) le_rfl (LaurentPolynomial.T k))) •
      gGePBWBasis N ψ α
    act ≠ 0 ∧
      (∀ r ∈ modeSetAt α dNegOne,
        ((gGePBWBasis N ψ).repr act)
          (α - Finsupp.single ⟨dNegOne, r⟩ 1 + Finsupp.single ⟨dTop, k + r⟩ 1) =
          -(α ⟨dNegOne, r⟩ : ℂ) * ((N : ℤ) + 1 : ℂ)) ∧
      (∀ β ∈ ((gGePBWBasis N ψ).repr act).support,
        (∃ r ∈ modeSetAt α dNegOne,
          β = α - Finsupp.single ⟨dNegOne, r⟩ 1 + Finsupp.single ⟨dTop, k + r⟩ 1) ∨
        lth β < lth α) := by
  dsimp only
  let dNegOne : LtDeg N := ⟨-1, by omega, by omega⟩
  let dTop : LtDeg N := ⟨(N : ℤ) - 1, by omega, by omega⟩
  let act := (UniversalEnvelopingAlgebra.ι ℂ (D (N : ℤ) (by omega) k) -
      algebraMap ℂ (UniversalEnvelopingAlgebra ℂ LoopWitt)
        (gGeModeFun N ψ (N : ℤ) le_rfl (LaurentPolynomial.T k))) •
    gGePBWBasis N ψ α
  let w := α.toMultiset.sort (· ≤ ·)
  have hw_len : w.length = lth α := by
    simp only [w, Multiset.length_sort, Finsupp.card_toMultiset_eq_degree, lth_def]
  have hterm_decomp : ∀ j : Fin w.length,
      ∃ err_j ∈ pbwSpanLt (gGe N) ψ (isCompl_gLtSubmodule_gGe N)
        (gLtBasis N) (gGeBasis N) (lth α),
        pbwMonomial ℂ LoopWitt (fun i ↦ (gLtBasis N i : LoopWitt)) (w.take j) •
          (UniversalEnvelopingAlgebra.ι ℂ
              ⁅D (N : ℤ) (by omega) k, (gLtBasis N (w.get j) : LoopWitt)⁆ •
            (pbwMonomial ℂ LoopWitt (fun i ↦ (gLtBasis N i : LoopWitt)) (w.drop (j + 1)) •
              whittakerGen (gGe N) ψ)) =
        (if (w.get j).deg = dNegOne then
          (-((N : ℤ) + 1 : ℂ)) •
            gGePBWBasis N ψ
              (α - Finsupp.single (w.get j) 1 + Finsupp.single ⟨dTop, k + (w.get j).mode⟩ 1)
        else 0) + err_j := by
    intro j
    let y : PBWMode (LtDeg N) := w.get j
    have htake : (w.take j).length = j.1 := List.length_take_of_le (Nat.le_of_lt j.2)
    have hdrop : (w.drop (j + 1)).length = w.length - (j.1 + 1) := List.length_drop
    have hbr : ⁅D (N : ℤ) (by omega) k, (gLtBasis N y : LoopWitt)⁆ =
        ((y.deg.1 - (N : ℤ) : ℤ) : ℂ) •
          D ((N : ℤ) + y.deg.1) (by have := y.deg.2.1; omega) (k + y.mode) := by
      rw [coe_gLtBasis, lie_D]
      have hge : -1 ≤ (N : ℤ) + y.deg.1 := by have := y.deg.2.1; omega
      simp only [hge, ↓reduceDIte]
      rw [← Int.cast_smul_eq_zsmul ℂ]
    by_cases hdeg : y.deg = dNegOne
    · have hcoeff_eq : ((y.deg.1 - (N : ℤ) : ℤ) : ℂ) = -((N : ℤ) + 1 : ℂ) := by
        have hy1 : y.deg.1 = -1 := congrArg Subtype.val hdeg
        rw [hy1]
        push_cast
        ring
      have hD_eq : D ((N : ℤ) + y.deg.1) (by have := y.deg.2.1; omega) (k + y.mode) =
          (gLtBasis N ⟨dTop, k + y.mode⟩ : LoopWitt) := by
        rw [coe_gLtBasis]
        have hy1 : y.deg.1 = -1 := congrArg Subtype.val hdeg
        congr 1
        dsimp [dTop]
        omega
      let w' : List (PBWMode (LtDeg N)) :=
        w.take j ++ ⟨dTop, k + y.mode⟩ :: w.drop (j + 1)
      have hw'_len : w'.length = lth α := by
        simp only [w', List.length_append, List.length_cons, htake, hdrop, ← hw_len]
        omega
      have hw'_multi : Multiset.toFinsupp (w' : Multiset (PBWMode (LtDeg N))) =
          α - Finsupp.single y 1 + Finsupp.single ⟨dTop, k + y.mode⟩ 1 := by
        have hms : (w' : Multiset (PBWMode (LtDeg N))) =
            ⟨dTop, k + y.mode⟩ ::ₘ
              ((w.take j ++ w.drop (j + 1) : List (PBWMode (LtDeg N))) :
                Multiset (PBWMode (LtDeg N))) := by
          refine Multiset.coe_eq_coe.mpr ?_
          dsimp only [w']
          simp [List.perm_middle]
        have hdrop_eq :
            Multiset.toFinsupp
              ((w.take j ++ w.drop (j + 1) : List (PBWMode (LtDeg N))) :
                Multiset (PBWMode (LtDeg N))) = α - Finsupp.single y 1 := by
          convert toFinsupp_sort_take_append_drop α j
        rw [hms, ← Multiset.singleton_add, map_add, Multiset.toFinsupp_singleton,
          hdrop_eq, add_comm]
      obtain ⟨err, herr_mem, hw'_eq⟩ :=
        pbwMonomial_smul_eq_pbwBasisVec_add_pbwSpanLt (gGe N) ψ (isCompl_gLtSubmodule_gGe N)
          (gLtBasis N) (gGeBasis N) w'
      rw [hw'_len] at herr_mem
      refine ⟨(-((N : ℤ) + 1 : ℂ)) • err, Submodule.smul_mem _ _ herr_mem, ?_⟩
      dsimp only [y] at hdeg
      simp only [hdeg, ↓reduceIte]
      rw [hbr, hcoeff_eq, hD_eq, map_smul, smul_assoc,
        smul_comm (pbwMonomial _ _ _ (w.take j)),
        ← mul_smul (UniversalEnvelopingAlgebra.ι ℂ (gLtBasis N ⟨dTop, k + y.mode⟩ : LoopWitt)),
        ← pbwMonomial_cons ℂ LoopWitt (fun i ↦ (gLtBasis N i : LoopWitt)),
        ← mul_smul, ← pbwMonomial_append]
      change (-((N : ℤ) + 1 : ℂ)) •
          (pbwMonomial ℂ LoopWitt (fun i ↦ (gLtBasis N i : LoopWitt)) w' •
            whittakerGen (gGe N) ψ) = _
      rw [hw'_eq, smul_add]
      congr 2
      rw [pbwBasisVec_gGe_eq]
      congr 1
      convert hw'_multi
    · have hdeg' : (w.get j).deg ≠ dNegOne := hdeg
      simp only [hdeg', ↓reduceIte, zero_add]
      have hy0 : 0 ≤ y.deg.1 := by
        have hy1 : y.deg.1 ≠ -1 := fun h ↦ hdeg (Subtype.ext h)
        have := y.deg.2.1
        omega
      let c_sc : ℂ := ((y.deg.1 - (N : ℤ) : ℤ) : ℂ) *
        gGeModeFun N ψ ((N : ℤ) + y.deg.1) (by omega) (LaurentPolynomial.T (k + y.mode))
      have hsplit :
          UniversalEnvelopingAlgebra.ι ℂ
              (D ((N : ℤ) + y.deg.1) (by have := y.deg.2.1; omega) (k + y.mode)) =
            gGeShiftedOp N ψ ((N : ℤ) + y.deg.1) (by omega) (k + y.mode) +
              algebraMap ℂ (UniversalEnvelopingAlgebra ℂ LoopWitt)
                (gGeModeFun N ψ ((N : ℤ) + y.deg.1) (by omega)
                  (LaurentPolynomial.T (k + y.mode))) :=
        (sub_add_cancel _ _).symm
      have hterm_eq :
          pbwMonomial ℂ LoopWitt (fun i ↦ (gLtBasis N i : LoopWitt)) (w.take j) •
            (UniversalEnvelopingAlgebra.ι ℂ
                ⁅D (N : ℤ) (by omega) k, (gLtBasis N y : LoopWitt)⁆ •
              (pbwMonomial ℂ LoopWitt (fun i ↦ (gLtBasis N i : LoopWitt)) (w.drop (j + 1)) •
                whittakerGen (gGe N) ψ)) =
          ((y.deg.1 - (N : ℤ) : ℤ) : ℂ) •
            (pbwMonomial ℂ LoopWitt (fun i ↦ (gLtBasis N i : LoopWitt)) (w.take j) •
              (gGeShiftedOp N ψ ((N : ℤ) + y.deg.1) (by omega) (k + y.mode) •
                (pbwMonomial ℂ LoopWitt (fun i ↦ (gLtBasis N i : LoopWitt)) (w.drop (j + 1)) •
                  whittakerGen (gGe N) ψ))) +
          c_sc •
            (pbwMonomial ℂ LoopWitt (fun i ↦ (gLtBasis N i : LoopWitt))
                (w.take j ++ w.drop (j + 1)) •
              whittakerGen (gGe N) ψ) := by
        rw [hbr, map_smul, smul_assoc, smul_comm (pbwMonomial _ _ _ (w.take j)), hsplit,
          add_smul, smul_add, smul_add, algebraMap_smul,
          smul_comm (pbwMonomial ℂ LoopWitt (fun i ↦ (gLtBasis N i : LoopWitt)) (w.take j))
            (gGeModeFun _ _ _ _ _),
          ← mul_smul (pbwMonomial ℂ LoopWitt (fun i ↦ (gLtBasis N i : LoopWitt)) (w.take j))
            (pbwMonomial ℂ LoopWitt (fun i ↦ (gLtBasis N i : LoopWitt)) (w.drop (j + 1)))
            (whittakerGen (gGe N) ψ),
          ← pbwMonomial_append]
        dsimp only [c_sc]
        rw [← smul_smul]
      refine ⟨_, ?_, hterm_eq⟩
      refine Submodule.add_mem _ ?_ ?_
      · refine Submodule.smul_mem _ _ ?_
        have hdrop_mem := gGeShiftedOp_smul_pbwMonomial_mem_pbwSpanLt_succ ψ
          (w.drop (j + 1)).length (by omega : (N : ℤ) ≤ (N : ℤ) + y.deg.1) (k + y.mode)
          (w.drop (j + 1)) le_rfl
        have hleft := pbwMonomial_smul_mem_pbwSpanLt (gGe N) ψ (isCompl_gLtSubmodule_gGe N)
          (gLtBasis N) (gGeBasis N) (w.take j) hdrop_mem
        exact pbwSpanLt_mono (gGe N) ψ (isCompl_gLtSubmodule_gGe N) (gLtBasis N) (gGeBasis N)
          (by omega) hleft
      · refine Submodule.smul_mem _ c_sc ?_
        obtain ⟨err, herr_mem, hw''_eq⟩ :=
          pbwMonomial_smul_eq_pbwBasisVec_add_pbwSpanLt (gGe N) ψ (isCompl_gLtSubmodule_gGe N)
            (gLtBasis N) (gGeBasis N) (w.take j ++ w.drop (j + 1))
        have hw''_len : (w.take j ++ w.drop (j + 1)).length = lth α - 1 := by
          simp only [List.length_append, htake, hdrop, ← hw_len]
          omega
        rw [hw''_eq]
        refine Submodule.add_mem _ ?_
          (pbwSpanLt_mono (gGe N) ψ (isCompl_gLtSubmodule_gGe N) (gLtBasis N) (gGeBasis N)
            (by omega) herr_mem)
        refine pbwBasisVec_mem_pbwSpanLt (gGe N) ψ (isCompl_gLtSubmodule_gGe N)
          (gLtBasis N) (gGeBasis N) ?_
        have hlth_w'' : ∀ (d : DecidableEq (PBWMode (LtDeg N))),
            lth (@Multiset.toFinsupp _ d ((w.take j ++ w.drop (j + 1) : List (PBWMode (LtDeg N))) :
              Multiset (PBWMode (LtDeg N)))) = (w.take j ++ w.drop (j + 1)).length := fun d ↦ by
          convert lth_toFinsupp_coe (w.take j ++ w.drop (j + 1))
        rw [hlth_w'' _, hw''_len]
        omega
  choose err_j herr_j_mem herr_j_eq using hterm_decomp
  let err_tot := ∑ j : Fin w.length, err_j j
  have herr_tot_mem : err_tot ∈ pbwSpanLt (gGe N) ψ (isCompl_gLtSubmodule_gGe N)
      (gLtBasis N) (gGeBasis N) (lth α) :=
    Submodule.sum_mem _ fun j _ ↦ herr_j_mem j
  have hact_eq :
      act =
        (∑ j : Fin w.length,
          if (w.get j).deg = dNegOne then
            (-((N : ℤ) + 1 : ℂ)) •
              gGePBWBasis N ψ
                (α - Finsupp.single (w.get j) 1 + Finsupp.single ⟨dTop, k + (w.get j).mode⟩ 1)
          else 0) + err_tot := by
    dsimp only [act, err_tot]
    rw [shifted_smul_gGePBWBasis_eq_sum ψ le_rfl k α, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ herr_j_eq j
  have hcoord_main :
      ∀ r ∈ modeSetAt α dNegOne,
        ((gGePBWBasis N ψ).repr act)
          (α - Finsupp.single ⟨dNegOne, r⟩ 1 + Finsupp.single ⟨dTop, k + r⟩ 1) =
          -(α ⟨dNegOne, r⟩ : ℂ) * ((N : ℤ) + 1 : ℂ) := by
    intro r hr
    let β_r := α - Finsupp.single ⟨dNegOne, r⟩ 1 + Finsupp.single ⟨dTop, k + r⟩ 1
    have hr_pos : 1 ≤ α ⟨dNegOne, r⟩ := by
      simp only [modeSetAt_def, Finset.mem_image, Finset.mem_filter,
        Finsupp.mem_support_iff] at hr
      rcases hr with ⟨p, ⟨hp_nz, hp_deg⟩, rfl⟩
      have hp_eq : p = ⟨dNegOne, p.mode⟩ := PBWMode.ext hp_deg rfl
      rw [← hp_eq]
      exact Nat.one_le_iff_ne_zero.mpr hp_nz
    have hlth_βr : lth β_r = lth α := by
      have hle_single : Finsupp.single ⟨dNegOne, r⟩ 1 ≤ α :=
        Finsupp.single_le_iff.mpr hr_pos
      have hsub_add : α - Finsupp.single ⟨dNegOne, r⟩ 1 + Finsupp.single ⟨dNegOne, r⟩ 1 = α :=
        tsub_add_cancel_of_le hle_single
      calc
        lth β_r = lth (α - Finsupp.single ⟨dNegOne, r⟩ 1) + lth (Finsupp.single ⟨dTop, k + r⟩ 1) :=
          lth_add _ _
        _ = lth (α - Finsupp.single ⟨dNegOne, r⟩ 1) + lth (Finsupp.single ⟨dNegOne, r⟩ 1) := by
          simp
        _ = lth (α - Finsupp.single ⟨dNegOne, r⟩ 1 + Finsupp.single ⟨dNegOne, r⟩ 1) :=
          (lth_add _ _).symm
        _ = lth α := by rw [hsub_add]
    have herr_zero : ((gGePBWBasis N ψ).repr err_tot) β_r = 0 := by
      by_contra hne
      have hlt := mem_support_repr_of_mem_pbwSpanLt ψ herr_tot_mem
        (Finsupp.mem_support_iff.mpr hne)
      omega
    have hsum_eval : ∀ (s : Finset (Fin w.length))
        (f : Fin w.length → (PBWMode (LtDeg N) →₀ ℕ) →₀ ℂ),
        (∑ x ∈ s, f x) β_r = ∑ x ∈ s, f x β_r := by
      intro s f
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => simp [Finset.sum_insert ha, Finsupp.add_apply, ih]
    rw [hact_eq, LinearEquiv.map_add, Finsupp.add_apply _ _ β_r, herr_zero, add_zero, map_sum,
      hsum_eval]
    have hterm_j : ∀ j : Fin w.length,
        ((gGePBWBasis N ψ).repr
          (if (w.get j).deg = dNegOne then
            (-((N : ℤ) + 1 : ℂ)) •
              gGePBWBasis N ψ
                (α - Finsupp.single (w.get j) 1 + Finsupp.single ⟨dTop, k + (w.get j).mode⟩ 1)
          else 0)) β_r =
        if w.get j = ⟨dNegOne, r⟩ then -((N : ℤ) + 1 : ℂ) else 0 := by
      intro j
      by_cases hdeg : (w.get j).deg = dNegOne
      · simp only [hdeg, ↓reduceIte]
        by_cases hj_eq : w.get j = ⟨dNegOne, r⟩
        · simp only [hj_eq, ↓reduceIte, map_smul, Finsupp.smul_apply, (gGePBWBasis N ψ).repr_self]
          change -((N : ℤ) + 1 : ℂ) * (Finsupp.single β_r (1 : ℂ)) β_r = -((N : ℤ) + 1 : ℂ)
          simp
        · simp only [hj_eq, ↓reduceIte, map_smul, Finsupp.smul_apply, (gGePBWBasis N ψ).repr_self,
            Finsupp.single_apply, smul_eq_mul]
          have hβ_ne : α - Finsupp.single (w.get j) 1 +
              Finsupp.single ⟨dTop, k + (w.get j).mode⟩ 1 ≠ β_r := by
            intro heq
            have hj_mode : (w.get j).mode ≠ r := fun hm ↦ hj_eq (PBWMode.ext hdeg hm)
            let pt : PBWMode (LtDeg N) := ⟨dTop, k + (w.get j).mode⟩
            have htop_ne : (⟨dTop, k + r⟩ : PBWMode (LtDeg N)) ≠ pt := by
              intro h
              have hm : k + r = k + (w.get j).mode := congrArg PBWMode.mode h
              exact hj_mode (by omega)
            have hc := congrArg (fun f : PBWMode (LtDeg N) →₀ ℕ ↦ f pt) heq
            have hget_ne : w.get j ≠ pt := fun h ↦ by
              have hd : dNegOne = dTop := hdeg.symm.trans (congrArg PBWMode.deg h)
              have : (-1 : ℤ) = (N : ℤ) - 1 := congrArg Subtype.val hd
              omega
            have hneg_top_ne : ({ deg := dNegOne, mode := r } : PBWMode (LtDeg N)) ≠ pt := by
              intro h
              have hd : dNegOne = dTop := congrArg PBWMode.deg h
              have : (-1 : ℤ) = (N : ℤ) - 1 := congrArg Subtype.val hd
              omega
            simp only [β_r, Finsupp.coe_add, Pi.add_apply, Finsupp.coe_tsub, Pi.sub_apply,
              Finsupp.single_apply, htop_ne, hget_ne, hneg_top_ne, ↓reduceIte,
              tsub_zero, add_zero] at hc
            dsimp only [pt] at hc
            simp only [↓reduceIte] at hc
            exact absurd hc (Nat.succ_ne_self _)
          simp only [hβ_ne, ↓reduceIte, mul_zero]
      · have hj_ne : w.get j ≠ ⟨dNegOne, r⟩ := fun h ↦ hdeg (congrArg PBWMode.deg h)
        simp only [hdeg, hj_ne, ↓reduceIte, map_zero, Finsupp.zero_apply]
    have hsum_j :
        (∑ j : Fin w.length,
          ((gGePBWBasis N ψ).repr
            (if (w.get j).deg = dNegOne then
              (-((N : ℤ) + 1 : ℂ)) •
                gGePBWBasis N ψ
                  (α - Finsupp.single (w.get j) 1 + Finsupp.single ⟨dTop, k + (w.get j).mode⟩ 1)
            else 0)) β_r) =
        ∑ j : Fin w.length, if w.get j = ⟨dNegOne, r⟩ then -((N : ℤ) + 1 : ℂ) else 0 :=
      Finset.sum_congr rfl fun j _ ↦ hterm_j j
    rw [hsum_j]
    have hcount :
        (∑ j : Fin w.length, if w.get j = ⟨dNegOne, r⟩ then (1 : ℂ) else 0) =
          (α ⟨dNegOne, r⟩ : ℂ) := by
      have hlist : ∀ (l : List (PBWMode (LtDeg N))) (p : PBWMode (LtDeg N)),
          (∑ j : Fin l.length, if l.get j = p then (1 : ℂ) else 0) = (l.count p : ℂ) := by
        intro l p
        induction l with
        | nil => simp
        | cons a tl ihl =>
          change (∑ j : Fin (tl.length + 1), if (a :: tl).get j = p then (1 : ℂ) else 0) = _
          rw [Fin.sum_univ_succ]
          simp only [List.get_eq_getElem] at ihl
          simp only [List.get_eq_getElem, Fin.val_zero, Fin.val_succ, List.getElem_cons_zero,
            List.getElem_cons_succ, List.count_cons, beq_iff_eq]
          rw [ihl]
          by_cases hap : a = p <;> simp [hap, add_comm]
      rw [hlist w ⟨dNegOne, r⟩]
      congr 1
      dsimp only [w]
      rw [← Multiset.coe_count, Multiset.sort_eq, Finsupp.count_toMultiset]
    calc
      (∑ j : Fin w.length, if w.get j = ⟨dNegOne, r⟩ then -((N : ℤ) + 1 : ℂ) else 0) =
        -((N : ℤ) + 1 : ℂ) *
          ∑ j : Fin w.length, if w.get j = ⟨dNegOne, r⟩ then (1 : ℂ) else 0 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          split_ifs <;> ring
      _ = -((N : ℤ) + 1 : ℂ) * (α ⟨dNegOne, r⟩ : ℂ) := by rw [hcount]
      _ = -(α ⟨dNegOne, r⟩ : ℂ) * ((N : ℤ) + 1 : ℂ) := by ring
  refine ⟨?_, hcoord_main, ?_⟩
  · intro hact0
    have hdeg_mem : dNegOne ∈ degSet α := lthAt_pos_iff_mem_degSet.mp hpos
    rcases mem_degSet_iff.mp hdeg_mem with ⟨r, hr_supp⟩
    have hr_mode : r ∈ modeSetAt α dNegOne := by
      simp only [modeSetAt_def, Finset.mem_image, Finset.mem_filter]
      exact ⟨⟨dNegOne, r⟩, ⟨hr_supp, rfl⟩, rfl⟩
    have hc := hcoord_main r hr_mode
    have hact0' : act = 0 := hact0
    rw [hact0', map_zero, Finsupp.zero_apply] at hc
    have h1 : ((α ⟨dNegOne, r⟩ : ℤ) : ℂ) ≠ 0 := by
      exact_mod_cast Finsupp.mem_support_iff.mp hr_supp
    have h2 : ((N : ℤ) + 1 : ℂ) ≠ 0 := by exact_mod_cast (by omega : (N : ℤ) + 1 ≠ 0)
    exact mul_ne_zero (neg_ne_zero.mpr h1) h2 hc.symm
  · intro β hβ
    have hβ' : β ∈ ((gGePBWBasis N ψ).repr act).support := hβ
    rw [hact_eq, LinearEquiv.map_add] at hβ'
    rcases Finset.mem_union.mp (Finsupp.support_add hβ') with hmain | herr
    · rw [map_sum] at hmain
      obtain ⟨j, _, hj_supp⟩ :=
        Finset.mem_biUnion.mp (support_finset_sum_subset Finset.univ _ hmain)
      by_cases hdeg : (w.get j).deg = dNegOne
      · simp only [hdeg, ↓reduceIte, map_smul, (gGePBWBasis N ψ).repr_self] at hj_supp
        have hj_supp' := Finsupp.support_smul hj_supp
        rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hj_supp')]
        left
        refine ⟨(w.get j).mode, ?_, ?_⟩
        · have hj_mem : w.get j ∈ α.toMultiset := (Multiset.mem_sort (· ≤ ·)).mp (List.get_mem w j)
          simp only [modeSetAt_def, Finset.mem_image, Finset.mem_filter]
          exact ⟨w.get j, ⟨(Finsupp.mem_toMultiset _ _).mp hj_mem, hdeg⟩, rfl⟩
        · have hj_eq : w.get j = ⟨dNegOne, (w.get j).mode⟩ := PBWMode.ext hdeg rfl
          rw [hj_eq]
      · simp only [hdeg, ↓reduceIte, map_zero, Finsupp.support_zero, Finset.notMem_empty]
          at hj_supp
    · right
      exact mem_support_repr_of_mem_pbwSpanLt ψ herr_tot_mem herr

/-! ### 3. Proposition 3.6(2)(iii) and Claim -/

private lemma ι_gLtBasis_smul_pbwMonomial_mem_span {N : ℕ} (hN : 1 ≤ N)
    (ψ : WhittakerFunction (gGe N)) (n : ℕ)
    (hshift : ∀ {m : ℤ} (hmN : (N : ℤ) ≤ m) (k : ℤ) (α β : PBWMode (LtDeg N) →₀ ℕ),
      lth α ≤ n →
      β ∈ ((gGePBWBasis N ψ).repr (gGeShiftedOp N ψ m hmN k • gGePBWBasis N ψ α)).support →
      lthAt β ⟨-1, by omega, by omega⟩ ≤ lthAt α ⟨-1, by omega, by omega⟩)
    (x : PBWMode (LtDeg N))
    (zs : List (PBWMode (LtDeg N))) (hzs : zs.Pairwise (· ≤ ·)) (hzs_len : zs.length ≤ n) :
    let dNegOne : LtDeg N := ⟨-1, by omega, by omega⟩
    UniversalEnvelopingAlgebra.ι ℂ (gLtBasis N x : LoopWitt) •
      (pbwMonomial ℂ LoopWitt (fun i ↦ (gLtBasis N i : LoopWitt)) zs •
        whittakerGen (gGe N) ψ) ∈
    Submodule.span ℂ {v : UniversalWhittakerModule (gGe N) ψ |
      ∃ δ' : PBWMode (LtDeg N) →₀ ℕ,
        (lth δ' ≤ zs.length ∨
          δ' = Finsupp.single x 1 +
            Multiset.toFinsupp (zs : Multiset (PBWMode (LtDeg N)))) ∧
        lthAt δ' dNegOne ≤
          (if x.deg = dNegOne then 1 else 0) +
            lthAt (Multiset.toFinsupp (zs : Multiset (PBWMode (LtDeg N)))) dNegOne ∧
        v = gGePBWBasis N ψ δ'} := by
  dsimp only
  let dNegOne : LtDeg N := ⟨-1, by omega, by omega⟩
  suffices hstrong : ∀ (m : ℕ) (zs : List (PBWMode (LtDeg N))) (x : PBWMode (LtDeg N)),
      zs.length = m → zs.Pairwise (· ≤ ·) → zs.length ≤ n →
      UniversalEnvelopingAlgebra.ι ℂ (gLtBasis N x : LoopWitt) •
        (pbwMonomial ℂ LoopWitt (fun i ↦ (gLtBasis N i : LoopWitt)) zs •
          whittakerGen (gGe N) ψ) ∈
      Submodule.span ℂ {v : UniversalWhittakerModule (gGe N) ψ |
        ∃ δ' : PBWMode (LtDeg N) →₀ ℕ,
          (lth δ' ≤ zs.length ∨
            δ' = Finsupp.single x 1 +
              Multiset.toFinsupp (zs : Multiset (PBWMode (LtDeg N)))) ∧
          lthAt δ' dNegOne ≤
            (if x.deg = dNegOne then 1 else 0) +
              lthAt (Multiset.toFinsupp (zs : Multiset (PBWMode (LtDeg N)))) dNegOne ∧
          v = gGePBWBasis N ψ δ'} from
    hstrong zs.length zs x rfl hzs hzs_len
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih_len =>
    intro zs x hm hzs hzs_len
    cases zs with
    | nil =>
      have h1 : UniversalEnvelopingAlgebra.ι ℂ (gLtBasis N x : LoopWitt) •
          (pbwMonomial ℂ LoopWitt (fun i ↦ (gLtBasis N i : LoopWitt)) [] •
            whittakerGen (gGe N) ψ) =
          gGePBWBasis N ψ (Finsupp.single x 1) := by
        simp [gGePBWBasis_apply, Finsupp.toMultiset_single, pbwMonomial_cons, pbwMonomial_nil]
      rw [h1]
      exact Submodule.subset_span
        ⟨Finsupp.single x 1, Or.inr (by simp), by simp [lthAt_single], rfl⟩
    | cons z zs' =>
      have hzs'_pair : zs'.Pairwise (· ≤ ·) := (List.pairwise_cons.mp hzs).2
      have hms_z :
          Multiset.toFinsupp ((z :: zs' : List (PBWMode (LtDeg N))) :
            Multiset (PBWMode (LtDeg N))) =
          Finsupp.single z 1 + Multiset.toFinsupp (zs' : Multiset (PBWMode (LtDeg N))) :=
        toFinsupp_cons_coe z zs'
      by_cases hxz : x ≤ z
      · have hpair' : (x :: z :: zs').Pairwise (· ≤ ·) :=
          List.pairwise_cons.mpr ⟨fun q hq ↦ by
            rcases List.mem_cons.mp hq with rfl | hqs
            · exact hxz
            · exact le_trans hxz ((List.pairwise_cons.mp hzs).1 q hqs), hzs⟩
        rw [← mul_smul,
          ← pbwMonomial_cons ℂ LoopWitt (fun i ↦ (gLtBasis N i : LoopWitt)),
          pbwMonomial_sublist_eq_gGePBWBasis ψ hpair' (List.Sublist.refl _)]
        let δ' := Multiset.toFinsupp ((x :: z :: zs' : List (PBWMode (LtDeg N))) :
          Multiset (PBWMode (LtDeg N)))
        have hδ'_eq : δ' = Finsupp.single x 1 +
            Multiset.toFinsupp ((z :: zs' : List (PBWMode (LtDeg N))) :
              Multiset (PBWMode (LtDeg N))) :=
          toFinsupp_cons_coe x (z :: zs')
        refine Submodule.subset_span ⟨δ', Or.inr hδ'_eq, ?_, rfl⟩
        rw [hδ'_eq, lthAt_add, lthAt_single]
      · have hzx : z < x := lt_of_not_ge hxz
        have hcomm :
            UniversalEnvelopingAlgebra.ι ℂ (gLtBasis N x : LoopWitt) *
              UniversalEnvelopingAlgebra.ι ℂ (gLtBasis N z : LoopWitt) =
            UniversalEnvelopingAlgebra.ι ℂ (gLtBasis N z : LoopWitt) *
              UniversalEnvelopingAlgebra.ι ℂ (gLtBasis N x : LoopWitt) +
            UniversalEnvelopingAlgebra.ι ℂ
              ⁅(gLtBasis N x : LoopWitt), (gLtBasis N z : LoopWitt)⁆ := by
          have hlie :
              UniversalEnvelopingAlgebra.ι ℂ (gLtBasis N x : LoopWitt) *
                UniversalEnvelopingAlgebra.ι ℂ (gLtBasis N z : LoopWitt) -
              UniversalEnvelopingAlgebra.ι ℂ (gLtBasis N z : LoopWitt) *
                UniversalEnvelopingAlgebra.ι ℂ (gLtBasis N x : LoopWitt) =
              UniversalEnvelopingAlgebra.ι ℂ
                ⁅(gLtBasis N x : LoopWitt), (gLtBasis N z : LoopWitt)⁆ := by
            rw [LieHom.map_lie, LieRing.of_associative_ring_bracket]
          rw [add_comm]
          exact sub_eq_iff_eq_add.mp hlie
        simp only [pbwMonomial_cons]
        rw [← mul_smul, ← mul_assoc, hcomm, add_mul, add_smul, mul_smul]
        refine Submodule.add_mem _ ?_ ?_
        · have hrec := ih_len zs'.length (by rw [← hm]; simp) zs' x rfl
            hzs'_pair (by simp at hzs_len; omega)
          let targetSpan : Submodule ℂ (UniversalWhittakerModule (gGe N) ψ) :=
            Submodule.span ℂ {v : UniversalWhittakerModule (gGe N) ψ |
              ∃ δ' : PBWMode (LtDeg N) →₀ ℕ,
                (lth δ' ≤ (z :: zs').length ∨
                  δ' = Finsupp.single x 1 +
                    Multiset.toFinsupp ((z :: zs' : List (PBWMode (LtDeg N))) :
                      Multiset (PBWMode (LtDeg N)))) ∧
                lthAt δ' dNegOne ≤
                  (if x.deg = dNegOne then 1 else 0) +
                    lthAt (Multiset.toFinsupp ((z :: zs' : List (PBWMode (LtDeg N))) :
                      Multiset (PBWMode (LtDeg N)))) dNegOne ∧
                v = gGePBWBasis N ψ δ'}
          rw [mul_smul]
          change UniversalEnvelopingAlgebra.ι ℂ (gLtBasis N z : LoopWitt) • _ ∈ targetSpan
          refine Submodule.span_induction
            (p := fun v _ ↦
              UniversalEnvelopingAlgebra.ι ℂ (gLtBasis N z : LoopWitt) • v ∈ targetSpan)
            ?_ (by simp)
            (fun v₁ v₂ _ _ hv₁ hv₂ ↦ by rw [smul_add]; exact Submodule.add_mem targetSpan hv₁ hv₂)
            (fun c v₁ _ hv₁ ↦ by
              rw [smul_comm (UniversalEnvelopingAlgebra.ι ℂ (gLtBasis N z : LoopWitt)) c v₁]
              exact Submodule.smul_mem targetSpan c hv₁) hrec
          rintro _ ⟨δ₁, hδ₁_shape, hδ₁_le, rfl⟩
          rcases hδ₁_shape with hδ₁_len | rfl
          · rw [gGePBWBasis_apply]
            have hsort_lth : (δ₁.toMultiset.sort (· ≤ ·)).length = lth δ₁ := by
              simp only [Multiset.length_sort, Finsupp.card_toMultiset_eq_degree, lth_def]
            have hsort_len : (δ₁.toMultiset.sort (· ≤ ·)).length ≤ n := by
              simp only [List.length_cons] at hzs_len
              omega
            have hsort_lt : (δ₁.toMultiset.sort (· ≤ ·)).length < m := by
              rw [← hm]; simp only [List.length_cons]; omega
            have hsort_pair : (δ₁.toMultiset.sort (· ≤ ·)).Pairwise (· ≤ ·) :=
              Multiset.pairwise_sort _ (· ≤ ·)
            have hrec2 := ih_len (δ₁.toMultiset.sort (· ≤ ·)).length hsort_lt
              (δ₁.toMultiset.sort (· ≤ ·)) z rfl hsort_pair hsort_len
            refine Submodule.span_mono ?_ hrec2
            rintro _ ⟨δ₂, hδ₂_shape, hδ₂_le, rfl⟩
            have hsort_f :
                Multiset.toFinsupp ((δ₁.toMultiset.sort (· ≤ ·) : List (PBWMode (LtDeg N))) :
                  Multiset (PBWMode (LtDeg N))) = δ₁ := by
              rw [Multiset.sort_eq, Finsupp.toMultiset_toFinsupp]
            rw [hsort_f] at hδ₂_shape hδ₂_le
            refine ⟨δ₂, Or.inl ?_, ?_, rfl⟩
            · rcases hδ₂_shape with h2l | rfl
              · simp only [List.length_cons]; omega
              · simp only [lth_add, lth_single, List.length_cons]; omega
            · rw [hms_z, lthAt_add, lthAt_single]
              omega
          · let δ_top := Finsupp.single z 1 + (Finsupp.single x 1 +
              Multiset.toFinsupp (zs' : Multiset (PBWMode (LtDeg N))))
            have hpair_top : (z :: (Finsupp.single x 1 +
                Multiset.toFinsupp (zs' : Multiset (PBWMode (LtDeg N)))).toMultiset.sort
                  (· ≤ ·)).Pairwise (· ≤ ·) := by
              refine List.pairwise_cons.mpr ⟨?_, Multiset.pairwise_sort _ (· ≤ ·)⟩
              intro q hq
              have hq_mem : q ∈ (Finsupp.single x 1 +
                  Multiset.toFinsupp (zs' : Multiset (PBWMode (LtDeg N)))).toMultiset :=
                (Multiset.mem_sort (· ≤ ·)).mp hq
              have hq_supp := (Finsupp.mem_toMultiset _ _).mp hq_mem
              rcases Finset.mem_union.mp (Finsupp.support_add hq_supp) with hqx | hqzs
              · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hqx)]
                exact le_of_lt hzx
              · have hq_in_zs' : q ∈ zs' := by
                  have h1 := Finsupp.mem_support_iff.mp hqzs
                  simp only [Multiset.toFinsupp_apply, Multiset.coe_count] at h1
                  exact List.count_pos_iff.mp (Nat.pos_of_ne_zero h1)
                exact (List.pairwise_cons.mp hzs).1 q hq_in_zs'
            have htop_eq :
                UniversalEnvelopingAlgebra.ι ℂ (gLtBasis N z : LoopWitt) •
                  gGePBWBasis N ψ (Finsupp.single x 1 +
                    Multiset.toFinsupp (zs' : Multiset (PBWMode (LtDeg N)))) =
                gGePBWBasis N ψ δ_top := by
              rw [gGePBWBasis_apply, ← mul_smul,
                ← pbwMonomial_cons ℂ LoopWitt (fun i ↦ (gLtBasis N i : LoopWitt)),
                pbwMonomial_sublist_eq_gGePBWBasis ψ hpair_top (List.Sublist.refl _)]
              congr 1
              dsimp only [δ_top]
              rw [toFinsupp_cons_coe, Multiset.sort_eq, Finsupp.toMultiset_toFinsupp]
            rw [htop_eq]
            have hδ_top_eq : δ_top = Finsupp.single x 1 +
                Multiset.toFinsupp ((z :: zs' : List (PBWMode (LtDeg N))) :
                  Multiset (PBWMode (LtDeg N))) := by
              simp only [δ_top, hms_z]
              abel
            refine Submodule.subset_span ⟨δ_top, Or.inr hδ_top_eq, ?_, rfl⟩
            rw [hδ_top_eq, lthAt_add, lthAt_single]
        · rw [coe_gLtBasis, coe_gLtBasis, lie_D]
          by_cases hge_neg1 : -1 ≤ x.deg.1 + z.deg.1
          · simp only [hge_neg1, ↓reduceDIte]
            rw [← Int.cast_smul_eq_zsmul ℂ, map_smul (UniversalEnvelopingAlgebra.ι ℂ),
              Algebra.smul_mul_assoc, smul_assoc, mul_smul]
            refine Submodule.smul_mem _ ((z.deg.1 - x.deg.1 : ℤ) : ℂ) ?_
            by_cases hltN : x.deg.1 + z.deg.1 < (N : ℤ)
            · let q : PBWMode (LtDeg N) :=
                ⟨⟨x.deg.1 + z.deg.1, hge_neg1, hltN⟩, x.mode + z.mode⟩
              have hD_eq : D (x.deg.1 + z.deg.1) hge_neg1 (x.mode + z.mode) =
                  (gLtBasis N q : LoopWitt) := (coe_gLtBasis N q).symm
              rw [hD_eq]
              have hzs'_len : zs'.length ≤ n := by
                simp only [List.length_cons] at hzs_len
                omega
              have hrec_q := ih_len zs'.length (by rw [← hm]; simp) zs' q rfl hzs'_pair hzs'_len
              refine Submodule.span_mono ?_ hrec_q
              rintro _ ⟨δ₂, hδ₂_shape, hδ₂_le, rfl⟩
              refine ⟨δ₂, Or.inl ?_, ?_, rfl⟩
              · rcases hδ₂_shape with h2l | rfl
                · simp only [List.length_cons]; omega
                · simp only [lth_add, lth_single, lth_toFinsupp_coe, List.length_cons]
                  omega
              · rw [hms_z, lthAt_add, lthAt_single]
                change lthAt δ₂ dNegOne ≤
                  (if q.deg = dNegOne then 1 else 0) +
                    lthAt (Multiset.toFinsupp
                      (zs' : Multiset (PBWMode (LtDeg N)))) dNegOne at hδ₂_le
                by_cases hq_neg1 : q.deg = dNegOne
                · have hxz_neg1 : x.deg = dNegOne ∨ z.deg = dNegOne := by
                    by_contra hneither
                    push Not at hneither
                    have hx_ne : (x.deg : ℤ) ≠ -1 := fun h ↦ hneither.1 (Subtype.ext h)
                    have hz_ne : (z.deg : ℤ) ≠ -1 := fun h ↦ hneither.2 (Subtype.ext h)
                    have hx0 : (0 : ℤ) ≤ (x.deg : ℤ) :=
                      Int.add_one_le_iff.mpr (lt_of_le_of_ne x.deg.2.1 (Ne.symm hx_ne))
                    have hz0 : (0 : ℤ) ≤ (z.deg : ℤ) :=
                      Int.add_one_le_iff.mpr (lt_of_le_of_ne z.deg.2.1 (Ne.symm hz_ne))
                    have hq1 : (x.deg : ℤ) + (z.deg : ℤ) = -1 := congrArg Subtype.val hq_neg1
                    linarith
                  have hq_ite : (if q.deg = dNegOne then 1 else 0) ≤ 1 := by split_ifs; omega
                  rcases hxz_neg1 with hx_neg1 | hz_neg1
                  · rw [hx_neg1]
                    simp only [↓reduceIte]
                    omega
                  · rw [hz_neg1]
                    simp only [↓reduceIte]
                    omega
                · simp only [ite_eq_right_iff.mpr (fun h ↦ absurd h hq_neg1),
                    zero_add] at hδ₂_le ⊢
                  omega
            · have hgeN : (N : ℤ) ≤ x.deg.1 + z.deg.1 := not_lt.mp hltN
              let c_sc := gGeModeFun N ψ (x.deg.1 + z.deg.1) hgeN
                (LaurentPolynomial.T (x.mode + z.mode))
              have hsplit :
                  UniversalEnvelopingAlgebra.ι ℂ
                      (D (x.deg.1 + z.deg.1) hge_neg1 (x.mode + z.mode)) =
                    gGeShiftedOp N ψ (x.deg.1 + z.deg.1) hgeN (x.mode + z.mode) +
                      algebraMap ℂ (UniversalEnvelopingAlgebra ℂ LoopWitt) c_sc :=
                (sub_add_cancel _ _).symm
              rw [hsplit, add_smul, algebraMap_smul,
                pbwMonomial_sublist_eq_gGePBWBasis ψ hzs'_pair (List.Sublist.refl _)]
              let u_zs' := Multiset.toFinsupp (zs' : Multiset (PBWMode (LtDeg N)))
              refine Submodule.add_mem _ ?_ ?_
              · let supp_zs' := ((gGePBWBasis N ψ).repr
                  (gGeShiftedOp N ψ (x.deg.1 + z.deg.1) hgeN (x.mode + z.mode) •
                    gGePBWBasis N ψ u_zs')).support
                have hexp :
                    gGeShiftedOp N ψ (x.deg.1 + z.deg.1) hgeN (x.mode + z.mode) •
                      gGePBWBasis N ψ u_zs' =
                    ∑ γ ∈ supp_zs',
                      ((gGePBWBasis N ψ).repr
                        (gGeShiftedOp N ψ (x.deg.1 + z.deg.1) hgeN (x.mode + z.mode) •
                          gGePBWBasis N ψ u_zs') γ) • gGePBWBasis N ψ γ := by
                  conv_lhs =>
                    rw [← (gGePBWBasis N ψ).linearCombination_repr
                      (gGeShiftedOp N ψ (x.deg.1 + z.deg.1) hgeN (x.mode + z.mode) •
                        gGePBWBasis N ψ u_zs'), Finsupp.linearCombination_apply]
                  rfl
                rw [hexp]
                refine Submodule.sum_mem _ fun γ hγ ↦ Submodule.smul_mem _ _ ?_
                have hlth_zs' : lth u_zs' ≤ n := by
                  rw [lth_toFinsupp_coe]; simp at hzs_len; omega
                have hlen_γ : lth γ ≤ lth u_zs' :=
                  lth_le_of_mem_support_shifted_smul_gGePBWBasis ψ hgeN _ u_zs' γ hγ
                have hneg_γ := hshift hgeN (x.mode + z.mode) u_zs' γ hlth_zs' hγ
                refine Submodule.subset_span ⟨γ, Or.inl ?_, ?_, rfl⟩
                · rw [lth_toFinsupp_coe] at hlen_γ; simp only [List.length_cons]; omega
                · rw [hms_z, lthAt_add, lthAt_single]
                  dsimp only [u_zs', dNegOne] at hneg_γ ⊢
                  omega
              · refine Submodule.smul_mem _ c_sc (Submodule.subset_span ⟨u_zs', Or.inl ?_, ?_, rfl⟩)
                · rw [lth_toFinsupp_coe]; simp only [List.length_cons]; omega
                · rw [hms_z, lthAt_add, lthAt_single]
                  dsimp only [u_zs', dNegOne]
                  omega
          · simp only [hge_neg1, ↓reduceDIte, map_zero, zero_mul, zero_smul]
            exact Submodule.zero_mem _

private lemma pbwMonomial_smul_gGePBWBasis_mem_span {N : ℕ} (hN : 1 ≤ N)
    (ψ : WhittakerFunction (gGe N)) (n : ℕ)
    (hshift : ∀ {m : ℤ} (hmN : (N : ℤ) ≤ m) (k : ℤ) (α β : PBWMode (LtDeg N) →₀ ℕ),
      lth α ≤ n →
      β ∈ ((gGePBWBasis N ψ).repr (gGeShiftedOp N ψ m hmN k • gGePBWBasis N ψ α)).support →
      lthAt β ⟨-1, by omega, by omega⟩ ≤ lthAt α ⟨-1, by omega, by omega⟩)
    (u₁ : List (PBWMode (LtDeg N)))
    (γ : PBWMode (LtDeg N) →₀ ℕ) (hlen_tot : u₁.length + lth γ ≤ n + 1) :
    let dNegOne : LtDeg N := ⟨-1, by omega, by omega⟩
    pbwMonomial ℂ LoopWitt (fun i ↦ (gLtBasis N i : LoopWitt)) u₁ • gGePBWBasis N ψ γ ∈
      Submodule.span ℂ {v : UniversalWhittakerModule (gGe N) ψ |
        ∃ δ : PBWMode (LtDeg N) →₀ ℕ,
          lth δ ≤ u₁.length + lth γ ∧
          lthAt δ dNegOne ≤
            lthAt (Multiset.toFinsupp (u₁ : Multiset (PBWMode (LtDeg N)))) dNegOne +
              lthAt γ dNegOne ∧
          v = gGePBWBasis N ψ δ} := by
  dsimp only
  let dNegOne : LtDeg N := ⟨-1, by omega, by omega⟩
  induction u₁ with
  | nil =>
    rw [pbwMonomial_nil, one_smul]
    exact Submodule.subset_span ⟨γ, by simp, by simp, rfl⟩
  | cons x xs ih_u =>
    have hrec := ih_u (by simp at hlen_tot ⊢; omega)
    let targetSpan : Submodule ℂ (UniversalWhittakerModule (gGe N) ψ) :=
      Submodule.span ℂ {v : UniversalWhittakerModule (gGe N) ψ |
        ∃ δ : PBWMode (LtDeg N) →₀ ℕ,
          lth δ ≤ (x :: xs).length + lth γ ∧
          lthAt δ dNegOne ≤
            lthAt (Multiset.toFinsupp ((x :: xs : List (PBWMode (LtDeg N))) :
              Multiset (PBWMode (LtDeg N)))) dNegOne +
              lthAt γ dNegOne ∧
          v = gGePBWBasis N ψ δ}
    change pbwMonomial ℂ LoopWitt (fun i ↦ (gLtBasis N i : LoopWitt)) (x :: xs) •
      gGePBWBasis N ψ γ ∈ targetSpan
    simp only [pbwMonomial_cons]
    rw [mul_smul]
    refine Submodule.span_induction
      (p := fun v _ ↦ UniversalEnvelopingAlgebra.ι ℂ (gLtBasis N x : LoopWitt) • v ∈ targetSpan)
      ?_ (by simp)
      (fun v₁ v₂ _ _ hv₁ hv₂ ↦ by rw [smul_add]; exact Submodule.add_mem targetSpan hv₁ hv₂)
      (fun c v₁ _ hv₁ ↦ by
        rw [smul_comm (UniversalEnvelopingAlgebra.ι ℂ (gLtBasis N x : LoopWitt)) c v₁]
        exact Submodule.smul_mem targetSpan c hv₁) hrec
    rintro _ ⟨δ, hδ_len, hδ_le, rfl⟩
    rw [gGePBWBasis_apply]
    have hsort_len : (δ.toMultiset.sort (· ≤ ·)).length = lth δ := by
      simp only [Multiset.length_sort, Finsupp.card_toMultiset_eq_degree, lth_def]
    have hxs_len : (x :: xs).length = xs.length + 1 := List.length_cons
    have hstep := ι_gLtBasis_smul_pbwMonomial_mem_span hN ψ n hshift x
      (δ.toMultiset.sort (· ≤ ·)) (Multiset.pairwise_sort _ (· ≤ ·)) (by omega)
    refine Submodule.span_mono ?_ hstep
    rintro _ ⟨δ', hδ'_shape, hδ'_le, rfl⟩
    have hsort_f :
        Multiset.toFinsupp ((δ.toMultiset.sort (· ≤ ·) : List (PBWMode (LtDeg N))) :
          Multiset (PBWMode (LtDeg N))) = δ := by
      rw [Multiset.sort_eq, Finsupp.toMultiset_toFinsupp]
    rw [hsort_f] at hδ'_shape hδ'_le
    refine ⟨δ', ?_, ?_, rfl⟩
    · rcases hδ'_shape with h2l | rfl
      · omega
      · simp only [lth_add, lth_single]
        omega
    · rw [toFinsupp_cons_coe, lthAt_add, lthAt_single]
      dsimp only [dNegOne] at hδ'_le hδ_le ⊢
      omega

/-- Inductive invariant on $\mathrm{lth}_{-1}$, $\mathcal{T}_{\mathrm{set}}$, and degrees for
$(\mathrm{D}(m, k) - \psi_m(t^k)) \cdot u$ ($m \ge N$). -/
lemma modeSet_and_deg_of_lthAt_negOne_eq_aux {N : ℕ} (hN : 1 ≤ N)
    (ψ : WhittakerFunction (gGe N)) :
    ∀ (n : ℕ) {m : ℤ} (hmN : (N : ℤ) ≤ m) (k : ℤ) (α β : PBWMode (LtDeg N) →₀ ℕ),
      lth α ≤ n →
      β ∈ ((gGePBWBasis N ψ).repr (gGeShiftedOp N ψ m hmN k • gGePBWBasis N ψ α)).support →
      lthAt β ⟨-1, by omega, by omega⟩ ≤ lthAt α ⟨-1, by omega, by omega⟩ ∧
        (lthAt β ⟨-1, by omega, by omega⟩ = lthAt α ⟨-1, by omega, by omega⟩ →
          modeSet β ⊆ modeSet α ∧ ∀ z ∈ β.support, ∃ p ∈ α.support, z.deg ≤ p.deg) := by
  let dNegOne : LtDeg N := ⟨-1, by omega, by omega⟩
  intro n
  induction n with
  | zero =>
    intro m hmN k α β hlth hβ
    have hα0 : α = 0 := by
      ext p
      by_contra hp
      have hpos : 0 < α.degree :=
        Finset.sum_pos (fun q hq ↦ Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hq))
          ⟨p, Finsupp.mem_support_iff.mpr hp⟩
      rw [← lth_def] at hpos
      omega
    subst hα0
    rw [gGePBWBasis_zero, gGeShiftedOp_smul_whittakerGen, map_zero, Finsupp.support_zero] at hβ
    simp at hβ
  | succ n ih =>
    intro m hmN k α β hlth hβ
    let w := α.toMultiset.sort (· ≤ ·)
    have hw_pair : w.Pairwise (· ≤ ·) := Multiset.pairwise_sort _ (· ≤ ·)
    have hw_len : w.length = lth α := by
      simp only [w, Multiset.length_sort, Finsupp.card_toMultiset_eq_degree, lth_def]
    have hw_mem_α : ∀ x ∈ w, x ∈ α.support := fun x hx ↦
      (Finsupp.mem_toMultiset _ _).mp ((Multiset.mem_sort (· ≤ ·)).mp hx)
    rw [gGeShiftedOp_def, shifted_smul_gGePBWBasis_eq_sum ψ hmN k α, map_sum] at hβ
    obtain ⟨j, _, hj_supp⟩ :=
      Finset.mem_biUnion.mp (support_finset_sum_subset Finset.univ _ hβ)
    let y : PBWMode (LtDeg N) := w.get j
    have hy_supp : y ∈ α.support := hw_mem_α y (List.get_mem w j)
    have htake : (w.take j).length = j.1 := List.length_take_of_le (Nat.le_of_lt j.2)
    have hdrop : (w.drop (j + 1)).length = w.length - (j.1 + 1) := List.length_drop
    have hw_split : w = w.take j ++ (y :: w.drop (j + 1)) := by simp [w, y]
    let u_take := Multiset.toFinsupp ((w.take j : List (PBWMode (LtDeg N))) :
      Multiset (PBWMode (LtDeg N)))
    let u_drop := Multiset.toFinsupp ((w.drop (j + 1) : List (PBWMode (LtDeg N))) :
      Multiset (PBWMode (LtDeg N)))
    have hα_decomp : α = u_take + (Finsupp.single y 1 + u_drop) := by
      have hms : (w : Multiset (PBWMode (LtDeg N))) =
          ((w.take j : List (PBWMode (LtDeg N))) : Multiset (PBWMode (LtDeg N))) +
            ({y} + ((w.drop (j + 1) : List (PBWMode (LtDeg N))) :
              Multiset (PBWMode (LtDeg N)))) := by
        conv_lhs => rw [hw_split]
        rw [← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.singleton_add]
      have hms_w : (w : Multiset (PBWMode (LtDeg N))) = α.toMultiset := Multiset.sort_eq _ _
      rw [← Finsupp.toMultiset_toFinsupp α, ← hms_w, hms, map_add, map_add,
        Multiset.toFinsupp_singleton]
    have hdrop_pbw :
        pbwMonomial ℂ LoopWitt (fun i ↦ (gLtBasis N i : LoopWitt)) (w.drop (j + 1)) •
          whittakerGen (gGe N) ψ = gGePBWBasis N ψ u_drop :=
      pbwMonomial_sublist_eq_gGePBWBasis ψ hw_pair (by
        conv_rhs => rw [hw_split]
        exact List.Sublist.append (List.nil_sublist _) (List.Sublist.cons _ (List.Sublist.refl _)))
    have hbr : ⁅D m (by omega) k, (gLtBasis N y : LoopWitt)⁆ =
        ((y.deg.1 - m : ℤ) : ℂ) •
          D (m + y.deg.1) (by have := y.deg.2.1; omega) (k + y.mode) := by
      rw [coe_gLtBasis, lie_D]
      have hge : -1 ≤ m + y.deg.1 := by have := y.deg.2.1; omega
      simp only [hge, ↓reduceDIte]
      rw [← Int.cast_smul_eq_zsmul ℂ]
    have hdrop_le_y : ∀ z ∈ w.drop (j + 1), z.deg ≤ y.deg := by
      intro z hz
      have hyz : y ≤ z := by
        have hp_tail : (y :: w.drop (j + 1)).Pairwise (· ≤ ·) :=
          hw_pair.sublist (by
            conv_rhs => rw [hw_split]
            exact List.Sublist.append (List.nil_sublist _) (List.Sublist.refl _))
        exact (List.pairwise_cons.mp hp_tail).1 z hz
      rcases hyz with hlt | ⟨heq, _⟩
      · exact le_of_lt hlt
      · exact le_of_eq heq.symm
    by_cases hy_neg1 : y.deg = dNegOne
    · have hdrop_cnt_aux : ∀ l : List (PBWMode (LtDeg N)),
          (∀ z ∈ l, z.deg = dNegOne) →
          lthAt (Multiset.toFinsupp (l : Multiset (PBWMode (LtDeg N)))) dNegOne = l.length := by
        intro l
        induction l with
        | nil => intro _; simp
        | cons z zs ihz =>
          intro hzd
          rw [toFinsupp_cons_coe, lthAt_add, lthAt_single]
          simp only [hzd z (List.mem_cons_self ..), ↓reduceIte,
            ihz (fun q hq ↦ hzd q (List.mem_cons_of_mem z hq)), List.length_cons]
          omega
      have hα_neg1 : lthAt α dNegOne =
          lthAt u_take dNegOne + 1 + (w.drop (j + 1)).length := by
        have hlth_α : lthAt α dNegOne = lthAt (u_take + (Finsupp.single y 1 + u_drop)) dNegOne :=
          congrArg (fun f ↦ lthAt f dNegOne) hα_decomp
        rw [hlth_α, lthAt_add, lthAt_add, lthAt_single]
        simp only [hy_neg1, ↓reduceIte]
        rw [hdrop_cnt_aux (w.drop (j + 1)) (fun z hz ↦ by
            have hle := hdrop_le_y z hz
            ext1; have := z.deg.2.1; have : y.deg.1 = -1 := congrArg Subtype.val hy_neg1
            have : z.deg.1 ≤ y.deg.1 := hle; simp [dNegOne]; omega)]
        omega
      let S_neg : Submodule ℂ (UniversalWhittakerModule (gGe N) ψ) :=
        Submodule.span ℂ {v | ∃ γ : PBWMode (LtDeg N) →₀ ℕ,
          lthAt γ dNegOne < lthAt α dNegOne ∧ v = gGePBWBasis N ψ γ}
      have hterm_mem :
          pbwMonomial ℂ LoopWitt (fun i ↦ (gLtBasis N i : LoopWitt)) (w.take j) •
            (UniversalEnvelopingAlgebra.ι ℂ ⁅D m (by omega) k, (gLtBasis N y : LoopWitt)⁆ •
              (pbwMonomial ℂ LoopWitt (fun i ↦ (gLtBasis N i : LoopWitt)) (w.drop (j + 1)) •
                whittakerGen (gGe N) ψ)) ∈ S_neg := by
        rw [hbr, map_smul, smul_assoc, smul_comm (pbwMonomial _ _ _ (w.take j)), hdrop_pbw]
        refine Submodule.smul_mem S_neg _ ?_
        have hmid_mem :
            UniversalEnvelopingAlgebra.ι ℂ
                (D (m + y.deg.1) (by have := y.deg.2.1; omega) (k + y.mode)) •
              gGePBWBasis N ψ u_drop ∈
            Submodule.span ℂ {v | ∃ δ : PBWMode (LtDeg N) →₀ ℕ,
              lth δ ≤ (w.drop (j + 1)).length + 1 ∧
              lthAt δ dNegOne ≤ (w.drop (j + 1)).length ∧
              v = gGePBWBasis N ψ δ} := by
          by_cases hltN : m + y.deg.1 < (N : ℤ)
          · let y' : PBWMode (LtDeg N) :=
              ⟨⟨m + y.deg.1, by have := y.deg.2.1; omega, hltN⟩, k + y.mode⟩
            have hy'_ne : y'.deg ≠ dNegOne := fun h ↦ by
              have h1 : y'.deg.1 = -1 := congrArg Subtype.val h
              have h2 : -1 ≤ y.deg.1 := y.deg.2.1
              dsimp only [y', dNegOne] at h1; omega
            have hD_eq : D (m + y.deg.1) (by have := y.deg.2.1; omega) (k + y.mode) =
                (gLtBasis N y' : LoopWitt) := (coe_gLtBasis N y').symm
            rw [hD_eq, gGePBWBasis_apply, ← mul_smul,
              ← pbwMonomial_cons ℂ LoopWitt (fun i ↦ (gLtBasis N i : LoopWitt))]
            obtain ⟨err, herr_mem, heq⟩ :=
              pbwMonomial_smul_eq_pbwBasisVec_add_pbwSpanLt (gGe N) ψ
                (isCompl_gLtSubmodule_gGe N) (gLtBasis N) (gGeBasis N)
                (y' :: u_drop.toMultiset.sort (· ≤ ·))
            rw [heq, pbwBasisVec_gGe_eq]
            refine Submodule.add_mem _ ?_ ?_
            · let δ₀ := Multiset.toFinsupp
                ((y' :: u_drop.toMultiset.sort (· ≤ ·) : List (PBWMode (LtDeg N))) :
                  Multiset (PBWMode (LtDeg N)))
              have hδ₀_eq : δ₀ = Finsupp.single y' 1 + u_drop := by
                dsimp only [δ₀]
                rw [toFinsupp_cons_coe, Multiset.sort_eq, Finsupp.toMultiset_toFinsupp]
              refine Submodule.subset_span ⟨δ₀, ?_, ?_, by convert rfl⟩
              · rw [hδ₀_eq, lth_add, lth_single, lth_toFinsupp_coe]; omega
              · rw [hδ₀_eq, lthAt_add, lthAt_single]
                simp only [hy'_ne, ↓reduceIte, zero_add]
                have hu_neg1 := lthAt_le_lth u_drop dNegOne
                rwa [lth_toFinsupp_coe] at hu_neg1
            · refine Submodule.span_mono ?_ (pbwSpanLt_le_span_gGePBWBasis ψ _ herr_mem)
              rintro _ ⟨γ, hγ, rfl⟩
              have hγ_neg1 := lthAt_le_lth γ dNegOne
              have hlen : (y' :: u_drop.toMultiset.sort (· ≤ ·)).length =
                  (w.drop (j + 1)).length + 1 := by
                simp only [List.length_cons, Multiset.length_sort,
                  Finsupp.card_toMultiset_eq_degree, ← lth_def]
                rw [lth_toFinsupp_coe]
              exact ⟨γ, by omega, by omega, rfl⟩
          · have hgeN : (N : ℤ) ≤ m + y.deg.1 := not_lt.mp hltN
            let c_sc := gGeModeFun N ψ (m + y.deg.1) hgeN (LaurentPolynomial.T (k + y.mode))
            have hsplit :
                UniversalEnvelopingAlgebra.ι ℂ
                    (D (m + y.deg.1) (by have := y.deg.2.1; omega) (k + y.mode)) =
                  gGeShiftedOp N ψ (m + y.deg.1) hgeN (k + y.mode) +
                    algebraMap ℂ (UniversalEnvelopingAlgebra ℂ LoopWitt) c_sc :=
              (sub_add_cancel _ _).symm
            rw [hsplit, add_smul, algebraMap_smul]
            refine Submodule.add_mem _ ?_
              (Submodule.smul_mem _ c_sc (Submodule.subset_span ⟨u_drop, ?_, ?_, rfl⟩))
            · have hsh := gGeShiftedOp_smul_pbwMonomial_mem_pbwSpanLt_succ ψ
                (w.drop (j + 1)).length hgeN (k + y.mode) (w.drop (j + 1)) le_rfl
              rw [hdrop_pbw] at hsh
              refine Submodule.span_mono ?_ (pbwSpanLt_le_span_gGePBWBasis ψ _ hsh)
              rintro _ ⟨γ, hγ, rfl⟩
              have hγ_neg1 := lthAt_le_lth γ dNegOne
              exact ⟨γ, by omega, by omega, rfl⟩
            · rw [lth_toFinsupp_coe]; omega
            · have hu_neg1 := lthAt_le_lth u_drop dNegOne
              rwa [lth_toFinsupp_coe] at hu_neg1
        refine Submodule.span_induction (p := fun v _ ↦
            pbwMonomial ℂ LoopWitt (fun i ↦ (gLtBasis N i : LoopWitt)) (w.take j) • v ∈ S_neg)
          ?_ (by simp)
          (fun v₁ v₂ _ _ hv₁ hv₂ ↦ by rw [smul_add]; exact Submodule.add_mem S_neg hv₁ hv₂)
          (fun c v₁ _ hv₁ ↦ by rw [smul_comm]; exact Submodule.smul_mem S_neg c hv₁) hmid_mem
        rintro _ ⟨δ, hδ_len, hδ_le, rfl⟩
        have hlen_tot : (w.take j).length + lth δ ≤ n + 1 := by
          change lth δ ≤ (w.drop (j + 1)).length + 1 at hδ_len
          rw [htake]
          rw [hdrop] at hδ_len
          have hlen_sort : ((Finsupp.toMultiset α).sort (· ≤ ·)).length = lth α := hw_len
          omega
        have hleft := pbwMonomial_smul_gGePBWBasis_mem_span hN ψ n
          (fun hmN' k' α' β' hl' hβ' ↦ (ih hmN' k' α' β' hl' hβ').1)
          (w.take j) δ hlen_tot
        refine Submodule.span_mono ?_ hleft
        rintro _ ⟨γ, _, hγ_le, rfl⟩
        refine ⟨γ, ?_, rfl⟩
        change lthAt γ dNegOne ≤ lthAt u_take dNegOne + lthAt δ dNegOne at hγ_le
        dsimp only [u_take] at hα_neg1 hγ_le
        omega
      have hβ_lt : lthAt β dNegOne < lthAt α dNegOne :=
        mem_support_repr_span_gGePBWBasis ψ
          (P := fun γ ↦ lthAt γ dNegOne < lthAt α dNegOne) hterm_mem hj_supp
      exact ⟨le_of_lt hβ_lt, fun heq ↦ absurd heq (ne_of_lt hβ_lt)⟩
    · have hy0 : 0 ≤ y.deg.1 := by
        have hy1 : y.deg.1 ≠ -1 := fun h ↦ hy_neg1 (Subtype.ext h)
        have := y.deg.2.1; omega
      have htake_ge_y : ∀ x ∈ w.take j, y.deg ≤ x.deg := by
        intro x hx
        have hxy : x ≤ y := by
          have hp_pref : (w.take j ++ [y]).Pairwise (· ≤ ·) :=
            hw_pair.sublist (by
              conv_rhs => rw [hw_split]
              exact List.Sublist.append (List.Sublist.refl _)
                (List.Sublist.cons_cons y (List.nil_sublist _)))
          exact List.pairwise_append.mp hp_pref |>.2.2 x hx y (List.mem_singleton_self y)
        rcases hxy with hlt | ⟨heq, _⟩
        · exact le_of_lt hlt
        · exact le_of_eq heq.symm
      have hgeN : (N : ℤ) ≤ m + y.deg.1 := by omega
      let c_sc := gGeModeFun N ψ (m + y.deg.1) hgeN (LaurentPolynomial.T (k + y.mode))
      have hsplit :
          UniversalEnvelopingAlgebra.ι ℂ
              (D (m + y.deg.1) (by have := y.deg.2.1; omega) (k + y.mode)) =
            gGeShiftedOp N ψ (m + y.deg.1) hgeN (k + y.mode) +
              algebraMap ℂ (UniversalEnvelopingAlgebra ℂ LoopWitt) c_sc :=
        (sub_add_cancel _ _).symm
      have htake_neg1 : lthAt u_take dNegOne = 0 := by
        simp only [u_take, lthAt_def, Finsupp.sum, Multiset.toFinsupp_support,
          Multiset.toFinsupp_apply]
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        have hx_ge : y.deg ≤ x.deg := htake_ge_y x (Multiset.mem_toFinset.mp hx)
        have hx_ne : x.deg ≠ dNegOne := fun h ↦ by
          have h1 : x.deg.1 = -1 := congrArg Subtype.val h
          have h2 : y.deg.1 ≤ x.deg.1 := hx_ge
          omega
        simp [hx_ne]
      have hdrop_neg1 : lthAt u_drop dNegOne = lthAt α dNegOne := by
        rw [hα_decomp, lthAt_add, lthAt_add, lthAt_single]
        simp only [hy_neg1, ↓reduceIte, htake_neg1, zero_add]
      change β ∈ ((gGePBWBasis N ψ).repr
        (pbwMonomial ℂ LoopWitt (fun i ↦ (gLtBasis N i : LoopWitt)) (w.take j) •
          (UniversalEnvelopingAlgebra.ι ℂ
              ⁅D m (by omega) k, (gLtBasis N y : LoopWitt)⁆ •
            (pbwMonomial ℂ LoopWitt (fun i ↦ (gLtBasis N i : LoopWitt)) (w.drop (j + 1)) •
              whittakerGen (gGe N) ψ)))).support at hj_supp
      rw [hbr, map_smul (UniversalEnvelopingAlgebra.ι ℂ), smul_assoc,
        smul_comm (pbwMonomial _ _ _ (w.take j)), hsplit, add_smul,
        smul_add, smul_add, algebraMap_smul,
        smul_comm (pbwMonomial ℂ LoopWitt (fun i ↦ (gLtBasis N i : LoopWitt)) (w.take j)) c_sc,
        ← mul_smul (pbwMonomial ℂ LoopWitt (fun i ↦ (gLtBasis N i : LoopWitt)) (w.take j))
          (pbwMonomial ℂ LoopWitt (fun i ↦ (gLtBasis N i : LoopWitt)) (w.drop (j + 1)))
          (whittakerGen (gGe N) ψ),
        ← pbwMonomial_append, hdrop_pbw, LinearEquiv.map_add,
        LinearEquiv.map_smul, LinearEquiv.map_smul] at hj_supp
      rcases Finset.mem_union.mp (Finsupp.support_add hj_supp) with h1 | h2
      · have h1' := Finsupp.support_smul h1
        let supp_drop := ((gGePBWBasis N ψ).repr
          (gGeShiftedOp N ψ (m + y.deg.1) hgeN (k + y.mode) • gGePBWBasis N ψ u_drop)).support
        have hrepr_eq :
            gGeShiftedOp N ψ (m + y.deg.1) hgeN (k + y.mode) • gGePBWBasis N ψ u_drop =
              ∑ γ ∈ supp_drop,
                ((gGePBWBasis N ψ).repr
                  (gGeShiftedOp N ψ (m + y.deg.1) hgeN (k + y.mode) •
                    gGePBWBasis N ψ u_drop) γ) • gGePBWBasis N ψ γ := by
          conv_lhs =>
            rw [← (gGePBWBasis N ψ).linearCombination_repr
              (gGeShiftedOp N ψ (m + y.deg.1) hgeN (k + y.mode) • gGePBWBasis N ψ u_drop),
              Finsupp.linearCombination_apply]
          rfl
        rw [hrepr_eq, Finset.smul_sum, map_sum] at h1'
        obtain ⟨γ, hγ_supp, hβ_γ⟩ :=
          Finset.mem_biUnion.mp (support_finset_sum_subset supp_drop _ h1')
        rw [smul_comm, LinearEquiv.map_smul] at hβ_γ
        have hβ_γ' := Finsupp.support_smul hβ_γ
        have hlth_drop : lth u_drop = ((Finsupp.toMultiset α).sort (· ≤ ·)).length - (j.1 + 1) := by
          rw [lth_toFinsupp_coe, hdrop]
        obtain ⟨hγ_neg_le, hγ_eq_imp⟩ := ih hgeN (k + y.mode) u_drop γ
          (by have hlen_sort : ((Finsupp.toMultiset α).sort (· ≤ ·)).length = lth α := hw_len
              omega)
          hγ_supp
        have hγ_len_le : lth γ ≤ lth u_drop :=
          lth_le_of_mem_support_shifted_smul_gGePBWBasis ψ hgeN (k + y.mode) u_drop γ hγ_supp
        have hlen_tot : (w.take j).length + lth γ ≤ n + 1 := by
          have hlen_sort : ((Finsupp.toMultiset α).sort (· ≤ ·)).length = lth α := hw_len
          omega
        have hleft_mem := pbwMonomial_smul_gGePBWBasis_mem_span hN ψ n
          (fun hmN' k' α' β' hl' hβ' ↦ (ih hmN' k' α' β' hl' hβ').1)
          (w.take j) γ hlen_tot
        have hleft_mem' :
            pbwMonomial ℂ LoopWitt (fun i ↦ (gLtBasis N i : LoopWitt)) (w.take j) •
              gGePBWBasis N ψ γ ∈
            Submodule.span ℂ {u | ∃ δ : PBWMode (LtDeg N) →₀ ℕ,
              lthAt δ dNegOne ≤ lthAt u_take dNegOne + lthAt γ dNegOne ∧ u = gGePBWBasis N ψ δ} :=
          Submodule.span_mono (by rintro _ ⟨δ, _, hδ_neg, rfl⟩; exact ⟨δ, hδ_neg, rfl⟩) hleft_mem
        have hβ_neg_le : lthAt β dNegOne ≤ lthAt u_take dNegOne + lthAt γ dNegOne :=
          mem_support_repr_span_gGePBWBasis ψ
            (P := fun δ ↦ lthAt δ dNegOne ≤ lthAt u_take dNegOne + lthAt γ dNegOne)
            hleft_mem' hβ_γ'
        rw [htake_neg1, zero_add] at hβ_neg_le
        refine ⟨le_trans hβ_neg_le (hdrop_neg1 ▸ hγ_neg_le), fun hneg_eq ↦ ?_⟩
        have hγ_neg_eq : lthAt γ dNegOne = lthAt u_drop dNegOne := by
          dsimp only [dNegOne] at hβ_neg_le hdrop_neg1 ⊢
          omega
        obtain ⟨hγ_mode, hγ_deg⟩ := hγ_eq_imp hγ_neg_eq
        have hdeg_cmp : ∀ x ∈ w.take j, ∀ z ∈ γ.toMultiset.sort (· ≤ ·), z.deg ≤ x.deg := by
          intro x hx z hz
          obtain ⟨p, hp_drop, hzp⟩ := hγ_deg z
            ((Finsupp.mem_toMultiset _ _).mp ((Multiset.mem_sort (· ≤ ·)).mp hz))
          have hp_cnt : (w.drop (j + 1)).count p ≠ 0 := by
            simpa [u_drop] using Finsupp.mem_support_iff.mp hp_drop
          have hp_w : p ∈ w.drop (j + 1) := List.count_pos_iff.mp (Nat.pos_of_ne_zero hp_cnt)
          exact le_trans hzp (le_trans (hdrop_le_y p hp_w) (htake_ge_y x hx))
        rw [gGePBWBasis_apply, ← mul_smul, ← pbwMonomial_append,
          pbwMonomial_append_eq_gGePBWBasis ψ
            (hw_pair.sublist (List.take_sublist j w)) (Multiset.pairwise_sort _ (· ≤ ·))
            hdeg_cmp,
          (gGePBWBasis N ψ).repr_self, Finsupp.support_single,
          Finset.mem_singleton] at hβ_γ'
        · have hβ_eq : β = u_take + γ := by
            rw [hβ_γ']
            dsimp only [u_take]
            rw [← Multiset.coe_add, map_add, Multiset.sort_eq, Finsupp.toMultiset_toFinsupp]
          have hmem_left : ∀ q ∈ u_take.support, q ∈ α.support := fun q hq ↦ by
            rw [hα_decomp]
            exact Finsupp.mem_support_iff.mpr
              (Nat.ne_of_gt
                (Nat.add_pos_left (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hq)) _))
          have hmem_right : ∀ q ∈ u_drop.support, q ∈ α.support := fun q hq ↦ by
            rw [hα_decomp]
            exact Finsupp.mem_support_iff.mpr
              (Nat.ne_of_gt (Nat.add_pos_right _
                (Nat.add_pos_right _ (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hq)))))
          refine ⟨?_, ?_⟩
          · intro m₀ hm₀
            rw [hβ_eq, mem_modeSet_iff] at hm₀
            rcases hm₀ with ⟨r, hr⟩
            rcases Finset.mem_union.mp (Finsupp.support_add hr) with ht | hg
            · rw [mem_modeSet_iff]
              exact ⟨r, hmem_left _ ht⟩
            · obtain ⟨r', hr'⟩ := mem_modeSet_iff.mp (hγ_mode (mem_modeSet_iff.mpr ⟨r, hg⟩))
              rw [mem_modeSet_iff]
              exact ⟨r', hmem_right _ hr'⟩
          · intro z hz
            rw [hβ_eq] at hz
            rcases Finset.mem_union.mp (Finsupp.support_add hz) with ht | hg
            · exact ⟨z, hmem_left _ ht, le_rfl⟩
            · obtain ⟨p, hp_drop, hzp⟩ := hγ_deg z hg
              exact ⟨p, hmem_right _ hp_drop, hzp⟩
        · exact one_ne_zero
      · have h2_1 := Finsupp.support_smul h2
        rw [LinearEquiv.map_smul] at h2_1
        have h2' := Finsupp.support_smul h2_1
        have hsub_w : (w.take j ++ w.drop (j + 1)).Sublist w := by
          conv_rhs => rw [hw_split]
          exact List.Sublist.append (List.Sublist.refl _)
            (List.Sublist.cons _ (List.Sublist.refl _))
        rw [pbwMonomial_sublist_eq_gGePBWBasis ψ hw_pair hsub_w, (gGePBWBasis N ψ).repr_self,
          Finsupp.support_single, Finset.mem_singleton] at h2'
        · have hβ_le : β ≤ α := by
            have h1 := toFinsupp_coe_le_of_sublist hsub_w
            have h2'' : Multiset.toFinsupp (w : Multiset (PBWMode (LtDeg N))) = α := by
              dsimp only [w]; rw [Multiset.sort_eq, Finsupp.toMultiset_toFinsupp]
            convert h1 using 1
            rw [← h2'']
          have hβ_neg_le : lthAt β dNegOne ≤ lthAt α dNegOne := by
            have hsub : α = β + Finsupp.single y 1 := by
              rw [h2']
              have h_eq : ∀ (d : DecidableEq (PBWMode (LtDeg N))),
                  @Multiset.toFinsupp _ d ((w.take j ++ w.drop (j + 1) : List (PBWMode (LtDeg N))) :
                    Multiset (PBWMode (LtDeg N))) = α - Finsupp.single y 1 := fun d ↦ by
                convert toFinsupp_sort_take_append_drop α j
              rw [h_eq _]
              exact (tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr
                (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hy_supp)))).symm
            rw [hsub, lthAt_add]; omega
          refine ⟨hβ_neg_le, fun _ ↦ ⟨modeSet_subset_of_le hβ_le, fun z hz ↦ ⟨z, ?_, le_rfl⟩⟩⟩
          rw [Finsupp.mem_support_iff] at hz ⊢
          exact fun h0 ↦ hz (Nat.eq_zero_of_le_zero (h0 ▸ hβ_le z))
        · exact one_ne_zero

/-- **Proposition 3.6(2)(iii) and Claim**: for any $m \ge N$,
$k \in \mathbb{Z}$, and PBW basis element $u$, every basis element $w_n$ in the support of
$(\mathrm{D}(m, k) - \psi_m(t^k)) \cdot u$ with $\mathrm{lth}_{-1}(w_n) = \mathrm{lth}_{-1}(u)$
satisfies $\mathcal{T}_{\mathrm{set}}(w_n) \subseteq \mathcal{T}_{\mathrm{set}}(u)$. -/
theorem modeSet_subset_of_lthAt_negOne_eq {N : ℕ} (hN : 1 ≤ N)
    (ψ : WhittakerFunction (gGe N)) {m : ℤ} (hmN : (N : ℤ) ≤ m) (k : ℤ)
    {α β : PBWMode (LtDeg N) →₀ ℕ}
    (hβ : β ∈ ((gGePBWBasis N ψ).repr
      ((UniversalEnvelopingAlgebra.ι ℂ (D m (by omega) k) -
          algebraMap ℂ (UniversalEnvelopingAlgebra ℂ LoopWitt)
            (gGeModeFun N ψ m hmN (LaurentPolynomial.T k))) •
        gGePBWBasis N ψ α)).support)
    (hneg_eq : lthAt β ⟨-1, by omega, by omega⟩ = lthAt α ⟨-1, by omega, by omega⟩) :
    modeSet β ⊆ modeSet α :=
  ((modeSet_and_deg_of_lthAt_negOne_eq_aux hN ψ (lth α) hmN k α β le_rfl hβ).2 hneg_eq).1

end Papers.arxiv_2509_24574
