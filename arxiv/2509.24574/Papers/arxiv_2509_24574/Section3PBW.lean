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

public import Papers.arxiv_2509_24574.Section3Setup

/-!
# PBW Action Helpers and Lemma 3.5 for $W(\mathfrak{g}_{\ge N}, \psi)$

Helper lemmas on PBW basis supports, word sorting, and **Lemma 3.5**
for universal Whittaker modules $W(\mathfrak{g}_{\ge N}, \psi)$ over the loop Witt algebra, from:

* Zhiqiang Li, Shaobin Tan, Qing Wang, *Whittaker modules over the loop Virasoro algebra*,
  `arXiv:2509.24574v1`.

## Main Results

* `shifted_smul_gGePBWBasis_eq_sum`, `lth_le_of_mem_support_shifted_smul_gGePBWBasis`: **Lemma
  3.5**, giving the Leibniz commutator expansion of
  $(\mathrm{D}(m, k) - \psi_m(t^k)) \cdot u$ ($m \ge N$) on PBW basis vectors and the length
  bound $\mathrm{lth}(v_l) \le \mathrm{lth}(\mu)$.
* `ι_D_smul_pbwMonomial_of_nonneg`: action of $\mathrm{D}(d, l)$ ($d \ge N$) on PBW monomials
  supported in degrees $\ge 0$ stays within sublists of the monomial word.
-/

public section

namespace Papers.arxiv_2509_24574

open TauCeti.UniversalEnvelopingAlgebra
open scoped LaurentPolynomial

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. PBW Basis Coordinate and Word-Sorting Helpers -/

/-- The shifted enveloping algebra operator $\iota(\mathrm{D}(m, k)) - \psi_m(t^k)$
for $m \ge N$. -/
@[expose] noncomputable def gGeShiftedOp (N : ℕ) (ψ : WhittakerFunction (gGe N))
    (m : ℤ) (hmN : (N : ℤ) ≤ m) (k : ℤ) : UniversalEnvelopingAlgebra ℂ LoopWitt :=
  UniversalEnvelopingAlgebra.ι ℂ (D m (by omega) k) -
    algebraMap ℂ (UniversalEnvelopingAlgebra ℂ LoopWitt)
      (gGeModeFun N ψ m hmN (LaurentPolynomial.T k))

theorem gGeShiftedOp_def (N : ℕ) (ψ : WhittakerFunction (gGe N))
    (m : ℤ) (hmN : (N : ℤ) ≤ m) (k : ℤ) :
    gGeShiftedOp N ψ m hmN k =
      UniversalEnvelopingAlgebra.ι ℂ (D m (by omega) k) -
        algebraMap ℂ (UniversalEnvelopingAlgebra ℂ LoopWitt)
          (gGeModeFun N ψ m hmN (LaurentPolynomial.T k)) :=
  rfl

lemma gGeShiftedOp_smul_whittakerGen {N : ℕ} (ψ : WhittakerFunction (gGe N))
    {m : ℤ} (hmN : (N : ℤ) ≤ m) (k : ℤ) :
    gGeShiftedOp N ψ m hmN k • whittakerGen (gGe N) ψ = 0 := by
  have hact :=
    whittakerGen_mem_whittakerSpace (gGe N) ψ ⟨D m (by omega) k, D_mem_gGe (by omega) hmN k⟩
  rw [TauCeti.UniversalEnvelopingAlgebra.asLieRingModule_bracket] at hact
  rw [gGeShiftedOp, sub_smul, algebraMap_smul, gGeModeFun_T, hact, sub_self]

lemma support_finset_sum_subset {ι α M : Type*} [DecidableEq α] [AddCommMonoid M]
    (s : Finset ι) (f : ι → α →₀ M) :
    (∑ i ∈ s, f i).support ⊆ s.biUnion (fun i ↦ (f i).support) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.biUnion_insert]
    exact Finsupp.support_add.trans (Finset.union_subset_union_right ih)

lemma pbwBasisVec_gGe_eq (N : ℕ) (ψ : WhittakerFunction (gGe N))
    (α : PBWMode (LtDeg N) →₀ ℕ) :
    pbwBasisVec (gGe N) ψ (isCompl_gLtSubmodule_gGe N) (gLtBasis N) (gGeBasis N) α =
      gGePBWBasis N ψ α := by
  rw [pbwBasisVec_apply, gGePBWBasis_apply]

lemma mem_support_repr_span_gGePBWBasis {N : ℕ} (ψ : WhittakerFunction (gGe N))
    {P : (PBWMode (LtDeg N) →₀ ℕ) → Prop} {v : UniversalWhittakerModule (gGe N) ψ}
    (hv : v ∈ Submodule.span ℂ {u | ∃ γ : PBWMode (LtDeg N) →₀ ℕ, P γ ∧ u = gGePBWBasis N ψ γ})
    {β : PBWMode (LtDeg N) →₀ ℕ} (hβ : β ∈ ((gGePBWBasis N ψ).repr v).support) :
    P β := by
  revert hβ
  refine Submodule.span_induction
    (p := fun u _ ↦ β ∈ ((gGePBWBasis N ψ).repr u).support → P β)
    ?_ (by simp)
    (fun v₁ v₂ _ _ ih₁ ih₂ h ↦ by
      rw [map_add] at h
      rcases Finset.mem_union.mp (Finsupp.support_add h) with h1 | h2
      · exact ih₁ h1
      · exact ih₂ h2)
    (fun c v₁ _ ih h ↦ by
      rw [map_smul] at h
      exact ih (Finsupp.support_smul h)) hv
  rintro _ ⟨γ, hγ, rfl⟩ h
  simp only [(gGePBWBasis N ψ).repr_self, Finsupp.support_single, ne_eq, one_ne_zero,
    not_false_eq_true, Finset.mem_singleton] at h
  rwa [h]

lemma mem_support_repr_of_mem_pbwSpanLt {N : ℕ} (ψ : WhittakerFunction (gGe N))
    {k : ℕ} {v : UniversalWhittakerModule (gGe N) ψ}
    (hv : v ∈ pbwSpanLt (gGe N) ψ (isCompl_gLtSubmodule_gGe N) (gLtBasis N) (gGeBasis N) k)
    {β : PBWMode (LtDeg N) →₀ ℕ} (hβ : β ∈ ((gGePBWBasis N ψ).repr v).support) :
    lth β < k := by
  revert hβ
  refine pbwSpanLt_induction (gGe N) ψ (isCompl_gLtSubmodule_gGe N) (gLtBasis N) (gGeBasis N)
    (p := fun u ↦ β ∈ ((gGePBWBasis N ψ).repr u).support → lth β < k) ?_ (by simp)
    (fun v₁ v₂ ih₁ ih₂ h ↦ by
      rw [LinearEquiv.map_add] at h
      rcases Finset.mem_union.mp (Finsupp.support_add h) with h1 | h2
      · exact ih₁ h1
      · exact ih₂ h2)
    (fun s v₁ ih h ↦ by
      rw [LinearEquiv.map_smul] at h
      exact ih (Finsupp.support_smul h)) hv
  intro γ hγ h
  rw [pbwBasisVec_gGe_eq] at h
  simp only [(gGePBWBasis N ψ).repr_self, Finsupp.support_single, ne_eq, one_ne_zero,
    not_false_eq_true, Finset.mem_singleton] at h
  rwa [h]

lemma pbwSpanLt_le_span_gGePBWBasis {N : ℕ} (ψ : WhittakerFunction (gGe N)) (k : ℕ) :
    pbwSpanLt (gGe N) ψ (isCompl_gLtSubmodule_gGe N) (gLtBasis N) (gGeBasis N) k ≤
      Submodule.span ℂ {v | ∃ γ : PBWMode (LtDeg N) →₀ ℕ,
        lth γ < k ∧ v = gGePBWBasis N ψ γ} := by
  intro v hv
  rw [← (gGePBWBasis N ψ).linearCombination_repr v, Finsupp.linearCombination_apply]
  refine Submodule.sum_mem _ fun γ hγ ↦ Submodule.smul_mem _ _ ?_
  exact Submodule.subset_span ⟨γ, mem_support_repr_of_mem_pbwSpanLt ψ hv hγ, rfl⟩

lemma lthAt_le_lth {R : Type*} (α : PBWMode R →₀ ℕ) (r : R) :
    lthAt α r ≤ lth α := by
  classical
  simp only [lthAt_def, lth_def, Finsupp.sum, Finsupp.degree]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  split_ifs <;> omega

private lemma commute_ι_gLtBasis_of_deg_eq {N : ℕ} {x z : PBWMode (LtDeg N)}
    (hdeg : x.deg = z.deg) :
    Commute (UniversalEnvelopingAlgebra.ι ℂ (gLtBasis N x : LoopWitt))
      (UniversalEnvelopingAlgebra.ι ℂ (gLtBasis N z : LoopWitt)) := by
  rw [commute_iff_eq]
  have hlie : UniversalEnvelopingAlgebra.ι ℂ (gLtBasis N x : LoopWitt) *
      UniversalEnvelopingAlgebra.ι ℂ (gLtBasis N z : LoopWitt) -
      UniversalEnvelopingAlgebra.ι ℂ (gLtBasis N z : LoopWitt) *
      UniversalEnvelopingAlgebra.ι ℂ (gLtBasis N x : LoopWitt) =
      UniversalEnvelopingAlgebra.ι ℂ ⁅(gLtBasis N x : LoopWitt), (gLtBasis N z : LoopWitt)⁆ := by
    rw [LieHom.map_lie, LieRing.of_associative_ring_bracket]
  have hbr0 : ⁅(gLtBasis N x : LoopWitt), (gLtBasis N z : LoopWitt)⁆ = 0 := by
    simp [coe_gLtBasis, lie_D, hdeg]
  rw [hbr0, map_zero] at hlie
  exact sub_eq_zero.mp hlie

private lemma pairwise_perm_eq_gLt {N : ℕ} :
    ∀ {l₁ l₂ : List (PBWMode (LtDeg N))},
      l₁.Pairwise (· ≤ ·) → l₂.Pairwise (· ≤ ·) → l₁.Perm l₂ → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => absurd h.length_eq (by simp)
  | _ :: _, [], _, _, h => absurd h.length_eq (by simp)
  | a :: l₁, b :: l₂, hp₁, hp₂, hperm => by
    have hab : a = b := by
      have ha_mem : a ∈ b :: l₂ := hperm.subset (List.mem_cons_self ..)
      have hb_mem : b ∈ a :: l₁ := hperm.symm.subset (List.mem_cons_self ..)
      have h1 : a ≤ b := by
        rcases List.mem_cons.mp hb_mem with rfl | hb₁
        · exact le_rfl
        · exact (List.pairwise_cons.mp hp₁).1 b hb₁
      have h2 : b ≤ a := by
        rcases List.mem_cons.mp ha_mem with rfl | ha₂
        · exact le_rfl
        · exact (List.pairwise_cons.mp hp₂).1 a ha₂
      exact le_antisymm h1 h2
    subst hab
    congr 1
    exact pairwise_perm_eq_gLt (List.pairwise_cons.mp hp₁).2 (List.pairwise_cons.mp hp₂).2
      ((List.perm_cons a).mp hperm)

private noncomputable def insertMode {N : ℕ} (x : PBWMode (LtDeg N)) :
    List (PBWMode (LtDeg N)) → List (PBWMode (LtDeg N))
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertMode x ys

private noncomputable def sortModes {N : ℕ} :
    List (PBWMode (LtDeg N)) → List (PBWMode (LtDeg N))
  | [] => []
  | x :: xs => insertMode x (sortModes xs)

private lemma mem_insertMode {N : ℕ} (x z : PBWMode (LtDeg N)) :
    ∀ ys : List (PBWMode (LtDeg N)), z ∈ insertMode x ys ↔ z = x ∨ z ∈ ys
  | [] => by simp [insertMode]
  | y :: ys => by
    dsimp [insertMode]
    split_ifs
    · simp
    · simp [mem_insertMode x z ys, or_left_comm]

private lemma perm_insertMode {N : ℕ} (x : PBWMode (LtDeg N)) :
    ∀ ys : List (PBWMode (LtDeg N)), (insertMode x ys).Perm (x :: ys)
  | [] => List.Perm.refl _
  | y :: ys => by
    dsimp [insertMode]
    split_ifs
    · exact List.Perm.refl _
    · exact ((perm_insertMode x ys).cons y).trans (List.Perm.swap x y ys)

private lemma pairwise_insertMode {N : ℕ} (x : PBWMode (LtDeg N)) :
    ∀ {ys : List (PBWMode (LtDeg N))},
      ys.Pairwise (· ≤ ·) → (insertMode x ys).Pairwise (· ≤ ·)
  | [], _ => List.pairwise_singleton _ _
  | y :: ys, hp => by
    dsimp [insertMode]
    split_ifs with hxy
    · exact List.pairwise_cons.mpr ⟨fun z hz ↦ by
        rcases List.mem_cons.mp hz with rfl | hzs
        · exact hxy
        · exact le_trans hxy ((List.pairwise_cons.mp hp).1 z hzs), hp⟩
    · refine List.pairwise_cons.mpr
        ⟨fun z hz ↦ ?_, pairwise_insertMode x (List.pairwise_cons.mp hp).2⟩
      rcases (mem_insertMode x z ys).mp hz with rfl | hzs
      · exact le_of_lt (lt_of_not_ge hxy)
      · exact (List.pairwise_cons.mp hp).1 z hzs

private lemma pbwMonomial_insertMode_of_deg_ge {N : ℕ} (x : PBWMode (LtDeg N)) :
    ∀ {ys : List (PBWMode (LtDeg N))},
      ys.Pairwise (· ≤ ·) → (∀ z ∈ ys, z.deg ≤ x.deg) →
      pbwMonomial ℂ LoopWitt (fun i ↦ (gLtBasis N i : LoopWitt)) (x :: ys) =
        pbwMonomial ℂ LoopWitt (fun i ↦ (gLtBasis N i : LoopWitt)) (insertMode x ys)
  | [], _, _ => rfl
  | y :: ys, hpair, hdeg => by
    dsimp [insertMode]
    split_ifs with hxy
    · rfl
    · have hyx : y < x := lt_of_not_ge hxy
      have hy_deg : y.deg ≤ x.deg := hdeg y (List.mem_cons_self ..)
      have hdeg_eq : x.deg = y.deg := by
        rcases hyx with hlt | ⟨heq, _⟩
        · exact absurd hlt (not_lt_of_ge hy_deg)
        · exact heq.symm
      have hcomm := commute_ι_gLtBasis_of_deg_eq (N := N) hdeg_eq
      have ih := pbwMonomial_insertMode_of_deg_ge x (List.pairwise_cons.mp hpair).2
        (fun z hz ↦ hdeg z (List.mem_cons_of_mem y hz))
      simp only [pbwMonomial_cons] at ih ⊢
      rw [← mul_assoc, hcomm.eq, mul_assoc, ih]

lemma pbwMonomial_append_eq_gGePBWBasis {N : ℕ} (ψ : WhittakerFunction (gGe N))
    {w₁ w₂ : List (PBWMode (LtDeg N))}
    (hp₁ : w₁.Pairwise (· ≤ ·)) (hp₂ : w₂.Pairwise (· ≤ ·))
    (hdeg : ∀ x ∈ w₁, ∀ z ∈ w₂, z.deg ≤ x.deg) :
    pbwMonomial ℂ LoopWitt (fun i ↦ (gLtBasis N i : LoopWitt)) (w₁ ++ w₂) •
      whittakerGen (gGe N) ψ =
      gGePBWBasis N ψ (Multiset.toFinsupp ((w₁ ++ w₂ : List (PBWMode (LtDeg N))) :
        Multiset (PBWMode (LtDeg N)))) := by
  have hsort :
      ∀ {u₁ : List (PBWMode (LtDeg N))},
        u₁.Pairwise (· ≤ ·) → (∀ x ∈ u₁, ∀ z ∈ w₂, z.deg ≤ x.deg) →
        (sortModes (u₁ ++ w₂)).Pairwise (· ≤ ·) ∧
          (sortModes (u₁ ++ w₂)).Perm (u₁ ++ w₂) ∧
          pbwMonomial ℂ LoopWitt (fun i ↦ (gLtBasis N i : LoopWitt)) (u₁ ++ w₂) =
            pbwMonomial ℂ LoopWitt (fun i ↦ (gLtBasis N i : LoopWitt)) (sortModes (u₁ ++ w₂)) := by
    intro u₁
    induction u₁ with
    | nil =>
      intro _ _
      have hw₂_base :
          ∀ {l : List (PBWMode (LtDeg N))}, l.Pairwise (· ≤ ·) → sortModes l = l := by
        intro l
        induction l with
        | nil => intro _; rfl
        | cons a as iha =>
          intro hpa
          have has := iha (List.pairwise_cons.mp hpa).2
          dsimp [sortModes]
          rw [has]
          cases as with
          | nil => rfl
          | cons b bs =>
            dsimp [insertMode]
            rw [ite_eq_left_iff.mpr (fun h ↦
              absurd ((List.pairwise_cons.mp hpa).1 b (List.mem_cons_self ..)) h)]
      rw [List.nil_append, hw₂_base hp₂]
      exact ⟨hp₂, List.Perm.refl _, rfl⟩
    | cons x xs ih =>
      intro hpx hdegx
      have hp_xs : xs.Pairwise (· ≤ ·) := (List.pairwise_cons.mp hpx).2
      have hx_xs : ∀ z ∈ xs, x ≤ z := (List.pairwise_cons.mp hpx).1
      have hdeg_xs : ∀ a ∈ xs, ∀ z ∈ w₂, z.deg ≤ a.deg :=
        fun a ha z hz ↦ hdegx a (List.mem_cons_of_mem x ha) z hz
      obtain ⟨hp_s, hperm_s, hmon_s⟩ := ih hp_xs hdeg_xs
      refine ⟨pairwise_insertMode x hp_s,
        (perm_insertMode x _).trans (hperm_s.cons x), ?_⟩
      simp only [List.cons_append, sortModes, pbwMonomial_cons]
      rw [hmon_s,
        ← pbwMonomial_cons ℂ LoopWitt (fun i ↦ (gLtBasis N i : LoopWitt)) x
          (sortModes (xs ++ w₂))]
      exact pbwMonomial_insertMode_of_deg_ge x hp_s fun z hz ↦ by
        rcases List.mem_append.mp (hperm_s.mem_iff.mp hz) with hzs | hzw
        · rcases hx_xs z hzs with hlt | ⟨heq, _⟩
          · exact le_of_lt hlt
          · exact le_of_eq heq.symm
        · exact hdegx x (List.mem_cons_self ..) z hzw
  obtain ⟨hp_s, hperm_s, hmon_s⟩ := hsort hp₁ hdeg
  let α : PBWMode (LtDeg N) →₀ ℕ :=
    Multiset.toFinsupp ((w₁ ++ w₂ : List (PBWMode (LtDeg N))) : Multiset (PBWMode (LtDeg N)))
  have hperm : (α.toMultiset.sort (· ≤ ·)).Perm (sortModes (w₁ ++ w₂)) := by
    have hp1 : (α.toMultiset.sort (· ≤ ·)).Perm (w₁ ++ w₂) := by
      dsimp only [α]
      rw [Multiset.toFinsupp_toMultiset]
      exact Multiset.coe_eq_coe.mp (Multiset.sort_eq _ (· ≤ ·))
    exact hp1.trans hperm_s.symm
  have hsort_eq : α.toMultiset.sort (· ≤ ·) = sortModes (w₁ ++ w₂) :=
    pairwise_perm_eq_gLt (Multiset.pairwise_sort _ (· ≤ ·)) hp_s hperm
  rw [hmon_s, ← hsort_eq, ← gGePBWBasis_apply]

lemma pbwMonomial_sublist_eq_gGePBWBasis {N : ℕ} (ψ : WhittakerFunction (gGe N))
    {w u : List (PBWMode (LtDeg N))} (hp : w.Pairwise (· ≤ ·)) (hsub : u.Sublist w) :
    pbwMonomial ℂ LoopWitt (fun i ↦ (gLtBasis N i : LoopWitt)) u • whittakerGen (gGe N) ψ =
      gGePBWBasis N ψ (Multiset.toFinsupp (u : Multiset (PBWMode (LtDeg N)))) := by
  simpa using pbwMonomial_append_eq_gGePBWBasis ψ (hp.sublist hsub) List.Pairwise.nil
    (fun _ _ _ h ↦ absurd h List.not_mem_nil)

lemma lth_toFinsupp_coe {R : Type*} [DecidableEq R] (u : List (PBWMode R)) :
    lth (Multiset.toFinsupp (u : Multiset (PBWMode R))) = u.length := by
  change (Multiset.toFinsupp (u : Multiset (PBWMode R))).degree = u.length
  rw [← Finsupp.card_toMultiset_eq_degree, Multiset.toFinsupp_toMultiset, Multiset.coe_card]

lemma toFinsupp_coe_le_of_sublist {R : Type*} [DecidableEq R]
    {u w : List (PBWMode R)} (hsub : u.Sublist w) :
    Multiset.toFinsupp (u : Multiset (PBWMode R)) ≤
      Multiset.toFinsupp (w : Multiset (PBWMode R)) := by
  intro p
  simp only [Multiset.toFinsupp_apply, Multiset.coe_count]
  exact hsub.count_le p

lemma degSet_subset_of_le {R : Type*} {α β : PBWMode R →₀ ℕ} (hle : β ≤ α) :
    degSet β ⊆ degSet α := by
  intro r hr
  rw [mem_degSet_iff] at hr ⊢
  rcases hr with ⟨k, hk⟩
  refine ⟨k, Finsupp.mem_support_iff.mpr fun h0 ↦ ?_⟩
  rw [Finsupp.mem_support_iff] at hk
  exact hk (Nat.eq_zero_of_le_zero (h0 ▸ hle ⟨r, k⟩))

lemma modeSet_subset_of_le {R : Type*} {α β : PBWMode R →₀ ℕ} (hle : β ≤ α) :
    modeSet β ⊆ modeSet α := by
  intro k hk
  rw [mem_modeSet_iff] at hk ⊢
  rcases hk with ⟨r, hr⟩
  refine ⟨r, Finsupp.mem_support_iff.mpr fun h0 ↦ ?_⟩
  rw [Finsupp.mem_support_iff] at hr
  exact hr (Nat.eq_zero_of_le_zero (h0 ▸ hle ⟨r, k⟩))

lemma toFinsupp_erase_one_eq_sub_single {R : Type*} [DecidableEq R]
    (α : PBWMode R →₀ ℕ) (p : PBWMode R) :
    Multiset.toFinsupp (α.toMultiset.erase p) = α - Finsupp.single p 1 := by
  ext q
  simp only [Multiset.toFinsupp_apply, Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_apply]
  by_cases hqp : p = q
  · subst hqp
    simp [Multiset.count_erase_self]
  · simp [Multiset.count_erase_of_ne (Ne.symm hqp), hqp]

lemma toFinsupp_sort_take_append_drop {R : Type*} [LinearOrder R]
    (α : PBWMode R →₀ ℕ) (j : Fin (α.toMultiset.sort (· ≤ ·)).length) :
    Multiset.toFinsupp
        (((α.toMultiset.sort (· ≤ ·)).take j ++ (α.toMultiset.sort (· ≤ ·)).drop (j + 1) :
          List (PBWMode R)) : Multiset (PBWMode R)) =
      α - Finsupp.single ((α.toMultiset.sort (· ≤ ·)).get j) 1 := by
  let w := α.toMultiset.sort (· ≤ ·)
  have hw_split : w = w.take j ++ (w.get j :: w.drop (j + 1)) := by simp [w]
  have hms_w : (w : Multiset (PBWMode R)) = α.toMultiset := Multiset.sort_eq _ _
  have h1 : (w : Multiset (PBWMode R)) =
      (w.get j) ::ₘ ((w.take j ++ w.drop (j + 1) : List (PBWMode R)) : Multiset (PBWMode R)) := by
    refine Multiset.coe_eq_coe.mpr ?_
    conv_lhs => rw [hw_split]
    exact List.perm_middle
  have hms_erase : ((w.take j ++ w.drop (j + 1) : List (PBWMode R)) : Multiset (PBWMode R)) =
      α.toMultiset.erase (w.get j) := by
    have h2 : ((w.take j ++ w.drop (j + 1) : List (PBWMode R)) : Multiset (PBWMode R)) =
        (w : Multiset (PBWMode R)).erase (w.get j) := by
      rw [h1, Multiset.erase_cons_head]
    rw [h2, hms_w]
  rw [hms_erase, toFinsupp_erase_one_eq_sub_single]

/-! ### 2. Lemma 3.5 and Nonneg-Degree Monomial Action -/

/-- **Lemma 3.5 (Leibniz formula)**: exact commutator expansion of
$(\mathrm{D}(m, k) - \psi_m(t^k)) \cdot u$ for $m \ge N$ and $k \in \mathbb{Z}$ on any PBW basis
element $u \in B(\mathfrak{g}_{\ge N}, \psi)$. -/
theorem shifted_smul_gGePBWBasis_eq_sum {N : ℕ} (ψ : WhittakerFunction (gGe N))
    {m : ℤ} (hmN : (N : ℤ) ≤ m) (k : ℤ) (α : PBWMode (LtDeg N) →₀ ℕ) :
    let w := α.toMultiset.sort (· ≤ ·)
    (UniversalEnvelopingAlgebra.ι ℂ (D m (by omega) k) -
        algebraMap ℂ (UniversalEnvelopingAlgebra ℂ LoopWitt)
          (gGeModeFun N ψ m hmN (LaurentPolynomial.T k))) •
      gGePBWBasis N ψ α =
      ∑ j : Fin w.length,
        pbwMonomial ℂ LoopWitt (fun i ↦ (gLtBasis N i : LoopWitt)) (w.take j) •
          (UniversalEnvelopingAlgebra.ι ℂ
              ⁅D m (by omega) k, (gLtBasis N (w.get j) : LoopWitt)⁆ •
            (pbwMonomial ℂ LoopWitt (fun i ↦ (gLtBasis N i : LoopWitt)) (w.drop (j + 1)) •
              whittakerGen (gGe N) ψ)) := by
  dsimp only
  rw [gGePBWBasis_apply]
  have hcoeff : gGeModeFun N ψ m hmN (LaurentPolynomial.T k) =
      ψ.apply ⟨D m (by omega) k, D_mem_gGe (by omega) hmN k⟩ :=
    gGeModeFun_T N ψ m hmN k
  rw [hcoeff]
  exact shifted_smul_pbwMonomial (gGe N) ψ (fun i ↦ (gLtBasis N i : LoopWitt))
    (D_mem_gGe (by omega) hmN k) (α.toMultiset.sort (· ≤ ·))

lemma gGeShiftedOp_smul_pbwMonomial_mem_pbwSpanLt_succ {N : ℕ}
    (ψ : WhittakerFunction (gGe N)) :
    ∀ (n : ℕ) {m : ℤ} (hmN : (N : ℤ) ≤ m) (k : ℤ) (u : List (PBWMode (LtDeg N))),
      u.length ≤ n →
      gGeShiftedOp N ψ m hmN k •
        (pbwMonomial ℂ LoopWitt (fun i ↦ (gLtBasis N i : LoopWitt)) u •
          whittakerGen (gGe N) ψ) ∈
        pbwSpanLt (gGe N) ψ (isCompl_gLtSubmodule_gGe N) (gLtBasis N) (gGeBasis N)
          (u.length + 1) := by
  intro n
  induction n with
  | zero =>
    intro m hmN k u hu
    obtain rfl := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hu)
    rw [pbwMonomial_nil, one_smul, gGeShiftedOp_smul_whittakerGen]
    exact Submodule.zero_mem _
  | succ n ih =>
    intro m hmN k u hu
    have hleib := shifted_smul_pbwMonomial (gGe N) ψ (fun i ↦ (gLtBasis N i : LoopWitt))
      (D_mem_gGe (by omega) hmN k) u
    rw [← gGeModeFun_T N ψ m hmN k] at hleib
    change gGeShiftedOp N ψ m hmN k • _ = _ at hleib
    rw [hleib]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    let y : PBWMode (LtDeg N) := u.get j
    have hbr : ⁅D m (by omega) k, (gLtBasis N y : LoopWitt)⁆ =
        ((y.deg.1 - m : ℤ) : ℂ) • D (m + y.deg.1) (by have := y.deg.2.1; omega) (k + y.mode) := by
      rw [coe_gLtBasis, lie_D]
      have hge : -1 ≤ m + y.deg.1 := by have := y.deg.2.1; omega
      simp only [hge, ↓reduceDIte, Int.cast_smul_eq_zsmul]
    rw [hbr, map_smul, smul_assoc, smul_comm (pbwMonomial _ _ _ (u.take j))]
    refine Submodule.smul_mem _ ((y.deg.1 - m : ℤ) : ℂ) ?_
    have htake : (u.take j).length = j.1 := List.length_take_of_le (Nat.le_of_lt j.2)
    have hdrop : (u.drop (j + 1)).length = u.length - (j.1 + 1) := List.length_drop
    by_cases hltN : m + y.deg.1 < (N : ℤ)
    · let y' : PBWMode (LtDeg N) :=
        ⟨⟨m + y.deg.1, by have := y.deg.2.1; omega, hltN⟩, k + y.mode⟩
      have hD_eq : D (m + y.deg.1) (by have := y.deg.2.1; omega) (k + y.mode) =
          (gLtBasis N y' : LoopWitt) := (coe_gLtBasis N y').symm
      let u' : List (PBWMode (LtDeg N)) := u.take j ++ y' :: u.drop (j + 1)
      have hu'_len : u'.length = u.length := by
        simp only [u', List.length_append, List.length_cons, htake, hdrop]
        omega
      have hprod :
          pbwMonomial ℂ LoopWitt (fun i ↦ (gLtBasis N i : LoopWitt)) (u.take j) •
            (UniversalEnvelopingAlgebra.ι ℂ
                (D (m + y.deg.1) (by have := y.deg.2.1; omega) (k + y.mode)) •
              (pbwMonomial ℂ LoopWitt (fun i ↦ (gLtBasis N i : LoopWitt)) (u.drop (j + 1)) •
                whittakerGen (gGe N) ψ)) =
          pbwMonomial ℂ LoopWitt (fun i ↦ (gLtBasis N i : LoopWitt)) u' •
            whittakerGen (gGe N) ψ := by
        rw [hD_eq, ← mul_smul (UniversalEnvelopingAlgebra.ι ℂ (gLtBasis N y' : LoopWitt)),
          ← pbwMonomial_cons ℂ LoopWitt (fun i ↦ (gLtBasis N i : LoopWitt)),
          ← mul_smul, ← pbwMonomial_append]
      rw [hprod]
      obtain ⟨err, herr_mem, hu'_eq⟩ :=
        pbwMonomial_smul_eq_pbwBasisVec_add_pbwSpanLt (gGe N) ψ (isCompl_gLtSubmodule_gGe N)
          (gLtBasis N) (gGeBasis N) u'
      rw [hu'_eq]
      refine Submodule.add_mem _ ?_
        (pbwSpanLt_mono (gGe N) ψ (isCompl_gLtSubmodule_gGe N) (gLtBasis N) (gGeBasis N)
          (by omega) herr_mem)
      refine pbwBasisVec_mem_pbwSpanLt (gGe N) ψ (isCompl_gLtSubmodule_gGe N)
        (gLtBasis N) (gGeBasis N) ?_
      rw [@lth_toFinsupp_coe (LtDeg N) (@LinearOrder.toDecidableEq (LtDeg N) _) u', hu'_len]
      omega
    · have hgeN : (N : ℤ) ≤ m + y.deg.1 := not_lt.mp hltN
      let c_sc : ℂ := gGeModeFun N ψ (m + y.deg.1) hgeN (LaurentPolynomial.T (k + y.mode))
      have hsplit :
          UniversalEnvelopingAlgebra.ι ℂ
              (D (m + y.deg.1) (by have := y.deg.2.1; omega) (k + y.mode)) =
            gGeShiftedOp N ψ (m + y.deg.1) hgeN (k + y.mode) +
              algebraMap ℂ (UniversalEnvelopingAlgebra ℂ LoopWitt) c_sc :=
        (sub_add_cancel _ _).symm
      rw [hsplit, add_smul, smul_add]
      refine Submodule.add_mem _ ?_ ?_
      · have hdrop_le : (u.drop (j + 1)).length ≤ n := by omega
        have hih := ih hgeN (k + y.mode) (u.drop (j + 1)) hdrop_le
        have hleft := pbwMonomial_smul_mem_pbwSpanLt (gGe N) ψ (isCompl_gLtSubmodule_gGe N)
          (gLtBasis N) (gGeBasis N) (u.take j) hih
        exact pbwSpanLt_mono (gGe N) ψ (isCompl_gLtSubmodule_gGe N) (gLtBasis N) (gGeBasis N)
          (by omega) hleft
      · let u'' : List (PBWMode (LtDeg N)) := u.take j ++ u.drop (j + 1)
        have hu''_len : u''.length = u.length - 1 := by
          simp only [u'', List.length_append, htake, hdrop]
          omega
        have hsc_eq :
            pbwMonomial ℂ LoopWitt (fun i ↦ (gLtBasis N i : LoopWitt)) (u.take j) •
              (algebraMap ℂ (UniversalEnvelopingAlgebra ℂ LoopWitt) c_sc •
                (pbwMonomial ℂ LoopWitt (fun i ↦ (gLtBasis N i : LoopWitt)) (u.drop (j + 1)) •
                  whittakerGen (gGe N) ψ)) =
            c_sc • (pbwMonomial ℂ LoopWitt (fun i ↦ (gLtBasis N i : LoopWitt)) u'' •
              whittakerGen (gGe N) ψ) := by
          rw [algebraMap_smul, smul_comm _ c_sc, ← mul_smul, ← pbwMonomial_append]
        rw [hsc_eq]
        refine Submodule.smul_mem _ c_sc ?_
        obtain ⟨err, herr_mem, hu''_eq⟩ :=
          pbwMonomial_smul_eq_pbwBasisVec_add_pbwSpanLt (gGe N) ψ (isCompl_gLtSubmodule_gGe N)
            (gLtBasis N) (gGeBasis N) u''
        rw [hu''_eq]
        refine Submodule.add_mem _ ?_
          (pbwSpanLt_mono (gGe N) ψ (isCompl_gLtSubmodule_gGe N) (gLtBasis N) (gGeBasis N)
            (by omega) herr_mem)
        refine pbwBasisVec_mem_pbwSpanLt (gGe N) ψ (isCompl_gLtSubmodule_gGe N)
          (gLtBasis N) (gGeBasis N) ?_
        rw [@lth_toFinsupp_coe (LtDeg N) (@LinearOrder.toDecidableEq (LtDeg N) _) u'', hu''_len]
        omega

/-- **Lemma 3.5 (length bound)**: every PBW basis vector $v_l$
appearing with nonzero coefficient in $(\mathrm{D}(m, k) - \psi_m(t^k)) \cdot \mu$ ($m \ge N$)
satisfies $\mathrm{lth}(v_l) \le \mathrm{lth}(\mu)$. -/
theorem lth_le_of_mem_support_shifted_smul_gGePBWBasis {N : ℕ}
    (ψ : WhittakerFunction (gGe N)) {m : ℤ} (hmN : (N : ℤ) ≤ m) (k : ℤ)
    (α β : PBWMode (LtDeg N) →₀ ℕ)
    (hβ : β ∈ ((gGePBWBasis N ψ).repr
      ((UniversalEnvelopingAlgebra.ι ℂ (D m (by omega) k) -
          algebraMap ℂ (UniversalEnvelopingAlgebra ℂ LoopWitt)
            (gGeModeFun N ψ m hmN (LaurentPolynomial.T k))) •
        gGePBWBasis N ψ α)).support) :
    lth β ≤ lth α := by
  let w := α.toMultiset.sort (· ≤ ·)
  have hw_len : w.length = lth α := by
    simp only [w, Multiset.length_sort, Finsupp.card_toMultiset_eq_degree, lth_def]
  have hmem := gGeShiftedOp_smul_pbwMonomial_mem_pbwSpanLt_succ ψ w.length hmN k w le_rfl
  rw [gGeShiftedOp, ← gGePBWBasis_apply, hw_len] at hmem
  exact Nat.lt_succ_iff.mp (mem_support_repr_of_mem_pbwSpanLt ψ hmem hβ)

/-- Action of $\mathrm{D}(d, l)$ ($d \ge N$) on any PBW monomial supported in degrees $\ge 0$ lies
in the span of sublists of the monomial word. -/
lemma ι_D_smul_pbwMonomial_of_nonneg {N : ℕ} (ψ : WhittakerFunction (gGe N))
    {d : ℤ} (hdN : (N : ℤ) ≤ d) (l : ℤ) (u : List (PBWMode (LtDeg N)))
    (hu : ∀ x ∈ u, 0 ≤ x.deg.1) :
    UniversalEnvelopingAlgebra.ι ℂ (D d (by omega) l) •
        (pbwMonomial ℂ LoopWitt (fun i ↦ (gLtBasis N i : LoopWitt)) u •
          whittakerGen (gGe N) ψ) ∈
      Submodule.span ℂ {v | ∃ u' : List (PBWMode (LtDeg N)), u'.Sublist u ∧
        v = pbwMonomial ℂ LoopWitt (fun i ↦ (gLtBasis N i : LoopWitt)) u' •
          whittakerGen (gGe N) ψ} := by
  induction u generalizing d l with
  | nil =>
    have hact :=
      whittakerGen_mem_whittakerSpace (gGe N) ψ ⟨D d (by omega) l, D_mem_gGe (by omega) hdN l⟩
    rw [TauCeti.UniversalEnvelopingAlgebra.asLieRingModule_bracket] at hact
    rw [pbwMonomial_nil, one_smul, hact]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨[], List.Sublist.slnil, by simp⟩)
  | cons x xs ih =>
    have hx0 : 0 ≤ x.deg.1 := hu x (List.mem_cons_self ..)
    have hxs0 : ∀ z ∈ xs, 0 ≤ z.deg.1 := fun z hz ↦ hu z (List.mem_cons_of_mem x hz)
    have hcomm :
        UniversalEnvelopingAlgebra.ι ℂ (D d (by omega) l) *
          UniversalEnvelopingAlgebra.ι ℂ (gLtBasis N x : LoopWitt) =
        UniversalEnvelopingAlgebra.ι ℂ (gLtBasis N x : LoopWitt) *
          UniversalEnvelopingAlgebra.ι ℂ (D d (by omega) l) +
        ((x.deg.1 - d : ℤ) : ℂ) •
          UniversalEnvelopingAlgebra.ι ℂ
            (D (d + x.deg.1) (by omega) (l + x.mode)) := by
      have hlie :
          UniversalEnvelopingAlgebra.ι ℂ (D d (by omega) l) *
            UniversalEnvelopingAlgebra.ι ℂ (gLtBasis N x : LoopWitt) -
          UniversalEnvelopingAlgebra.ι ℂ (gLtBasis N x : LoopWitt) *
            UniversalEnvelopingAlgebra.ι ℂ (D d (by omega) l) =
          UniversalEnvelopingAlgebra.ι ℂ ⁅D d (by omega) l, (gLtBasis N x : LoopWitt)⁆ := by
        rw [LieHom.map_lie, LieRing.of_associative_ring_bracket]
      have hbr : ⁅D d (by omega) l, (gLtBasis N x : LoopWitt)⁆ =
          ((x.deg.1 - d : ℤ) : ℂ) • D (d + x.deg.1) (by omega) (l + x.mode) := by
        rw [coe_gLtBasis, lie_D]
        have hge : -1 ≤ d + x.deg.1 := by omega
        simp only [hge, ↓reduceDIte, Int.cast_smul_eq_zsmul]
      rw [hbr, map_smul] at hlie
      rw [add_comm]
      exact sub_eq_iff_eq_add.mp hlie
    simp only [pbwMonomial_cons]
    rw [← mul_smul, ← mul_assoc, hcomm, add_mul, add_smul,
      mul_assoc (UniversalEnvelopingAlgebra.ι ℂ (gLtBasis N x : LoopWitt)),
      mul_smul, mul_smul, smul_mul_assoc, smul_smul]
    refine Submodule.add_mem _ ?_ ?_
    · rw [mul_smul]
      refine Submodule.span_induction (p := fun v _ ↦
          UniversalEnvelopingAlgebra.ι ℂ (gLtBasis N x : LoopWitt) • v ∈
            Submodule.span ℂ {v | ∃ u' : List (PBWMode (LtDeg N)), u'.Sublist (x :: xs) ∧
              v = pbwMonomial ℂ LoopWitt (fun i ↦ (gLtBasis N i : LoopWitt)) u' •
                whittakerGen (gGe N) ψ}) ?_ ?_ ?_ ?_ (ih hdN l hxs0)
      · rintro _ ⟨u', hu', rfl⟩
        rw [← mul_smul, ← pbwMonomial_cons ℂ LoopWitt (fun i ↦ (gLtBasis N i : LoopWitt))]
        exact Submodule.subset_span ⟨x :: u', List.Sublist.cons_cons x hu', rfl⟩
      · simp
      · intro v₁ v₂ _ _ hv₁ hv₂; rw [smul_add]; exact Submodule.add_mem _ hv₁ hv₂
      · intro c v₁ _ hv₁; rw [smul_comm]; exact Submodule.smul_mem _ c hv₁
    · rw [smul_assoc, mul_smul]
      refine Submodule.smul_mem _ ((x.deg.1 - d : ℤ) : ℂ) ?_
      refine Submodule.span_mono ?_ (ih (by omega : (N : ℤ) ≤ d + x.deg.1) (l + x.mode) hxs0)
      rintro v ⟨u', hu', rfl⟩
      exact ⟨u', List.Sublist.cons x hu', rfl⟩

end Papers.arxiv_2509_24574
