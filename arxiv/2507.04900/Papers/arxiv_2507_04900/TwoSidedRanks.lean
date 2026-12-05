module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emrah Korkmaz and Hayrullah Ayık,
   "Combinatorial results for zero-divisors regarding right zero elements of order-preserving
   transformations", arXiv:2507.04900, https://arxiv.org/abs/2507.04900. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_04900.Defs
public import Papers.arxiv_2507_04900.IntervalOrderPreserving
public import Papers.arxiv_2507_04900.RestrictedRange
public import Papers.arxiv_2507_04900.RightRanks
public import Papers.arxiv_2507_04900.ZeroDivisors

/-!
# Generating Sets and Ranks of Two-Sided Zero-Divisor Semigroups $\mathsf{Z}_1$ and $\mathsf{Z}_n$

Complete formalization of Section 3 of `arXiv:2507.04900` on generating sets and semigroup ranks
of the two-sided zero-divisor subsemigroups $\mathsf{Z}_1$ and $\mathsf{Z}_n$ of $\mathcal{O}_n$:
small-chain ranks ($n = 3, 4$), generator families $H = \{\mu_i\}$, $K = \{\rho_i\}$, and
$M = \{\tau_i\}$ ($n \ge 5$), the shift isomorphism $\mathsf{Z}_1^* \simeq^* \mathsf{L}_{1, n-2}$
and Corollary 12, Lemma 13 ($\langle H \cup K \cup M \rangle = \mathsf{Z}_1$), Theorem 14
($\mathrm{rank}(\mathsf{Z}_1) = \mathrm{rank}(\mathsf{Z}_n) = 2n - 5$ via $H \cup M \cup \{\rho\}$),
and the decomposability analysis of $\rho$, under standard Lean axioms.

## Main declarations

- Small-chain ranks ($n = 3, 4$) and duality:
  `semigroupRank_twoSidedZeroDivisorSubsemigroupFirst_eq_last`,
  `semigroupRank_twoSidedZeroDivisorSubsemigroupFirst_three`,
  `semigroupRank_twoSidedZeroDivisorSubsemigroupLast_three`,
  `semigroupRank_twoSidedZeroDivisorSubsemigroupFirst_four`,
  `semigroupRank_twoSidedZeroDivisorSubsemigroupLast_four`.
- Generator families and $\mathsf{Z}_1^*$ ($5 \le n$): `muTrans`, `rhoTrans`, `tauTrans`,
  `tauTrans_pred_eq_gammaTrans_one`, `hGenSet`, `kGenSet`, `mGenSet`, `zOneStarSubsemigroup`,
  `zOneStarMulEquiv`, `hkSubtypeGenSet`, `image_zOneStarMulEquiv_hkSubtypeGenSet`,
  `isMinimalGeneratingSet_hkSubtypeGenSet`, `semigroupRank_zOneStarSubsemigroup` (Corollary 12).
- Generating sets and ranks of $\mathsf{Z}_1, \mathsf{Z}_n$ ($5 \le n$): `hkmSubtypeGenSet`,
  `isGeneratingSet_hkmSubtypeGenSet` (Lemma 13), `rhoWitnessTrans`,
  `muTrans_mul_rhoWitnessTrans_mul_tauTrans`, `hmRhoSubtypeGenSet`,
  `le_ncard_of_isGeneratingSet_twoSidedZeroDivisorFirst`,
  `isMinimalGeneratingSet_hmRhoSubtypeGenSet`,
  `semigroupRank_twoSidedZeroDivisorSubsemigroupFirst`,
  `semigroupRank_twoSidedZeroDivisorSubsemigroupLast` (Theorem 14),
  `isUndecomposable_rhoWitnessTrans_five`, `not_isUndecomposable_rhoWitnessTrans`.

## Source correspondence

- Section 3 (`\label{sec3}`, lines 429–464): small cases $n = 3, 4$, $\mu_i$, $\rho_i$, $\tau_i$,
  $H$, $K$, $M$, $\mathsf{Z}_1^*$, and `zOneStarMulEquiv`.
- Corollary 12 (`\label{c12}`, lines 468–470): `hkSubtypeGenSet`,
  `image_zOneStarMulEquiv_hkSubtypeGenSet`, `isMinimalGeneratingSet_hkSubtypeGenSet`,
  `semigroupRank_zOneStarSubsemigroup`.
- Lemma 13 (`\label{l13}`, lines 476–491): `hkmSubtypeGenSet`, `isGeneratingSet_hkmSubtypeGenSet`.
- Theorem 14 (`\label{t14}`, lines 495–508) & post-Theorem-14 remark (lines 510–519):
  `rhoWitnessTrans`, `muTrans_mul_rhoWitnessTrans_mul_tauTrans`, `hmRhoSubtypeGenSet`,
  `le_ncard_of_isGeneratingSet_twoSidedZeroDivisorFirst`,
  `isMinimalGeneratingSet_hmRhoSubtypeGenSet`,
  `semigroupRank_twoSidedZeroDivisorSubsemigroupFirst`,
  `semigroupRank_twoSidedZeroDivisorSubsemigroupLast`, `isUndecomposable_rhoWitnessTrans_five`,
  `not_isUndecomposable_rhoWitnessTrans`.

## Formalization notes

- Section 3, post-Theorem-3.5 remark: For $n \ge 5$, the paper factors
  $\rho = \alpha \beta$ with $\alpha, \beta = \rho_3 \in D_{n-3}(\mathsf{Z}_1)$ to conclude
  $\rho$ is not undecomposable in $\mathsf{Z}_1$. At $n = 5$, $\rho = (1, 1, 4, 4, 4) = \rho_3$,
  so $\rho$ is undecomposable (`isUndecomposable_rhoWitnessTrans_five`), whereas for $n \ge 6$
  both factors differ from $\rho$ (`not_isUndecomposable_rhoWitnessTrans`).
-/

public section

namespace Papers.arxiv_2507_04900

/-! ### 1. Private Enumeration Helpers and Transformations $\mu_i, \rho_i, \tau_i$ -/

private lemma mem_zOne_iff {n : ℕ} (hn : 2 ≤ n) {α : OrderPreservingChain n} :
    α ∈ twoSidedZeroDivisorSubsemigroupFirst hn ↔
      α ∈ twoSidedZeroDivisorSet (firstElem (by omega : 1 ≤ n)) := Iff.rfl

private lemma ncard_univ_sdiff_singleton {n : ℕ} (j : Chain n) :
    (Set.univ \ {j} : Set (Chain n)).ncard = n - 1 := by
  rw [Set.ncard_sdiff (Set.subset_univ {j}) (Set.toFinite _), Set.ncard_univ, natCard_chain,
    Set.ncard_singleton]

private lemma ncard_image_finset_Icc {α : Type*} {a b : ℕ} (_hab : a ≤ b) (f : ℕ → α)
    (hinj : Set.InjOn f (Finset.Icc a b : Set ℕ)) :
    (f '' (Finset.Icc a b : Set ℕ)).ncard = b + 1 - a :=
  hinj.ncard_image.trans (by rw [Set.ncard_coe_finset, Nat.card_Icc])

private lemma ncard_indexed_icc {α : Type*} (d : α) (a b : ℕ) (g : ∀ i, a ≤ i → i ≤ b → α)
    (hinj : ∀ i j (hi1 : a ≤ i) (hi2 : i ≤ b) (hj1 : a ≤ j) (hj2 : j ≤ b),
      g i hi1 hi2 = g j hj1 hj2 → i = j) :
    {x : α | ∃ (i : ℕ) (hi1 : a ≤ i) (hi2 : i ≤ b), x = g i hi1 hi2}.ncard =
      if a ≤ b then b + 1 - a else 0 := by
  split_ifs with hab
  · let f : ℕ → α := fun i ↦ if h : a ≤ i ∧ i ≤ b then g i h.1 h.2 else d
    have himg : f '' (Finset.Icc a b : Set ℕ) =
        {x : α | ∃ (i : ℕ) (hi1 : a ≤ i) (hi2 : i ≤ b), x = g i hi1 hi2} := Set.ext fun x ↦ by
      simp only [Set.mem_image, Finset.mem_coe, Finset.mem_Icc, Set.mem_ofPred_eq, f]
      exact ⟨fun ⟨i, hi, h⟩ ↦ ⟨i, hi.1, hi.2, by
          simp only [hi.1, hi.2, and_self, ↓reduceDIte] at h; exact h.symm⟩,
        fun ⟨i, hi1, hi2, hx⟩ ↦ ⟨i, ⟨hi1, hi2⟩, by simp only [hi1, hi2, and_self, ↓reduceDIte, hx]⟩⟩
    rw [← himg, ncard_image_finset_Icc hab f fun i hi j hj hij ↦ by
      rw [Finset.mem_coe, Finset.mem_Icc] at hi hj
      simp only [f, hi.1, hi.2, hj.1, hj.2, and_self, ↓reduceDIte] at hij
      exact hinj i j hi.1 hi.2 hj.1 hj.2 hij]
  · rw [show {x : α | ∃ (i : ℕ) (hi1 : a ≤ i) (hi2 : i ≤ b), x = g i hi1 hi2} = ∅ from
      Set.ext fun _ ↦ ⟨fun ⟨_, h1, h2, _⟩ ↦ by omega, False.elim⟩, Set.ncard_empty]

private def iterMul {M : Type*} [Semigroup M] (t : M) : ℕ → M
  | 0 => t | k + 1 => iterMul t k * t

private lemma foldl_val_map {M : Type*} [Semigroup M] (S : Subsemigroup M) (u : S) (r : List S) :
    (r.map Subtype.val).foldl (· * ·) u.1 = (r.foldl (· * ·) u).1 := by
  induction r generalizing u with | nil => rfl | cons y r ih => exact ih (u * y)

private lemma isGeneratingSet_subtype_iff_subset_closure {M : Type*} [Semigroup M]
    (S : Subsemigroup M) {B : Set M} (hBS : B ⊆ (S : Set M)) :
    IsGeneratingSet {x : S | x.1 ∈ B} ↔ (S : Set M) ⊆ Subsemigroup.closure B := by
  rw [isGeneratingSet_iff_forall_mem]; refine ⟨fun h m hm ↦ ?_, fun h ⟨m, hm⟩ ↦ ?_⟩
  · obtain ⟨a, l, ha, hl, hfold⟩ := mem_closure_iff_exists_list.mp (h ⟨m, hm⟩)
    exact mem_closure_iff_exists_list.mpr ⟨a.1, l.map Subtype.val, ha, fun b hb ↦ by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb; exact hl y hy,
      (foldl_val_map S a l).trans (congrArg Subtype.val hfold)⟩
  · obtain ⟨a, l, ha, hl, hfold⟩ := mem_closure_iff_exists_list.mp (h hm)
    have haux : ∀ (r : List M), (∀ b ∈ r, b ∈ B) → ∀ (u : S),
        ∃ l' : List S, (∀ y ∈ l', y.1 ∈ B) ∧ (l'.foldl (· * ·) u).1 = r.foldl (· * ·) u.1 := by
      intro r; induction r with
      | nil => exact fun _ _ ↦ ⟨[], fun _ hy ↦ False.elim (List.not_mem_nil hy), rfl⟩
      | cons b r ih =>
        intro hr u; have hbB : b ∈ B := hr b List.mem_cons_self
        obtain ⟨l', hl', hval⟩ := ih (fun c hc ↦ hr c (List.mem_cons_of_mem b hc))
          (u * ⟨b, hBS hbB⟩)
        exact ⟨⟨b, hBS hbB⟩ :: l', fun y hy ↦ (List.mem_cons.mp hy).elim (· ▸ hbB) (hl' y), hval⟩
    obtain ⟨l', hl', hval⟩ := haux l hl ⟨a, hBS ha⟩
    exact mem_closure_iff_exists_list.mpr ⟨⟨a, hBS ha⟩, l', ha, hl', Subtype.ext (hval.trans hfold)⟩

private lemma evalChainNat_bounds {n : ℕ} (α : OrderPreservingChain n) {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) : 1 ≤ evalChainNat α k ∧ evalChainNat α k ≤ n :=
  evalChainNat_eq α hk1 hkn ▸ ⟨(α.1.unop _).2.1, (α.1.unop _).2.2⟩

private lemma evalChainNat_mono {n : ℕ} (α : OrderPreservingChain n) {u v : ℕ}
    (hu1 : 1 ≤ u) (hvn : v ≤ n) (huv : u ≤ v) : evalChainNat α u ≤ evalChainNat α v := by
  rw [evalChainNat_eq α hu1 (by omega), evalChainNat_eq α (by omega) hvn]; exact α.2 huv

private lemma isCommutative_of_isGeneratingSet_singleton {S : Type*} [Semigroup S] {g : S}
    (hg : IsGeneratingSet ({g} : Set S)) (x y : S) : x * y = y * x := by
  rw [isGeneratingSet_iff_forall_mem] at hg
  have hcomm_g : ∀ z ∈ Subsemigroup.closure ({g} : Set S), z * g = g * z := fun z hz ↦
    Subsemigroup.closure_induction (fun _ ha ↦ by rw [Set.mem_singleton_iff.mp ha])
      (fun a b _ _ ha hb ↦ by rw [mul_assoc, hb, ← mul_assoc, ha, mul_assoc]) hz
  exact Subsemigroup.closure_induction
    (fun _ ha ↦ by rw [Set.mem_singleton_iff.mp ha]; exact hcomm_g x (hg x))
    (fun a b _ _ ha hb ↦ by rw [← mul_assoc, ha, mul_assoc, hb, ← mul_assoc]) (hg y)

/-- The transformation $\mu_i \in \mathcal{O}_n$ ($3 \le i \le n - 1$) sending $1, 2 \mapsto 1$,
$x \mapsto x$ for $3 \le x \le i$, and $x \mapsto x - 1$ for $i + 1 \le x \le n$. -/
@[expose] def muTrans {n : ℕ} (i : ℕ) (hi3 : 3 ≤ i) (_hin : i ≤ n - 1) : OrderPreservingChain n :=
  mkChainTrans (fun x ↦ if x ≤ 2 then 1 else if x ≤ i then x else x - 1)
    (fun x hx1 hxn ↦ by split_ifs <;> omega) (fun x y hx1 _ hxy ↦ by split_ifs <;> omega)

lemma muTrans_def {n : ℕ} (i : ℕ) (hi3 : 3 ≤ i) (hin : i ≤ n - 1) (x : Chain n) :
    ((muTrans i hi3 hin).1.unop x).1 =
      if x.1 ≤ 2 then 1 else if x.1 ≤ i then x.1 else x.1 - 1 := rfl

@[simp, grind =] lemma coe_muTrans_apply {n : ℕ} (i : ℕ) (hi3 : 3 ≤ i) (hin : i ≤ n - 1)
    (x : Chain n) :
    ((muTrans i hi3 hin).1.unop x).1 =
      if x.1 ≤ 2 then 1 else if x.1 ≤ i then x.1 else x.1 - 1 := rfl

/-- Every $\mu_i$ ($3 \le i \le n - 1$) belongs to $\mathsf{Z}_1$. -/
theorem muTrans_mem_twoSidedZeroDivisorSet_first {n : ℕ} (i : ℕ) (hi3 : 3 ≤ i)
    (hin : i ≤ n - 1) :
    muTrans i hi3 hin ∈ twoSidedZeroDivisorSet (firstElem (by omega : 1 ≤ n)) := by
  rw [mem_twoSidedZeroDivisorSet_first_iff (by omega : 2 ≤ n)]
  refine ⟨Subtype.ext (by simp), Subtype.ext (by simp), fun ⟨x, hx⟩ ↦ ?_⟩
  have hval := congrArg Subtype.val hx
  rw [coe_muTrans_apply, coe_lastElem] at hval; have := x.2.2; split_ifs at hval <;> omega

/-- Every $\mu_i$ ($3 \le i \le n - 1$) is order-decreasing. -/
theorem isOrderDecreasing_muTrans {n : ℕ} (i : ℕ) (hi3 : 3 ≤ i) (hin : i ≤ n - 1) :
    IsOrderDecreasing (muTrans i hi3 hin) := by
  rw [isOrderDecreasing_iff]; intro x; change ((muTrans i hi3 hin).1.unop x).1 ≤ x.1
  rw [coe_muTrans_apply]; have := x.2.1; split_ifs <;> omega

/-- Distinct indices $3 \le i, j \le n - 1$ determine distinct transformations $\mu_i$. -/
theorem muTrans_eq_iff {n : ℕ} {i j : ℕ} (hi3 : 3 ≤ i) (hin : i ≤ n - 1)
    (hj3 : 3 ≤ j) (hjn : j ≤ n - 1) :
    muTrans i hi3 hin = muTrans j hj3 hjn ↔ i = j := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; rfl⟩
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · have hval := congrArg (fun α : OrderPreservingChain n ↦
      (α.1.unop (chainElem (i + 1) (by omega) (by omega))).1) h
    rw [coe_muTrans_apply, coe_muTrans_apply, coe_chainElem] at hval; split_ifs at hval <;> omega
  · rfl
  · have hval := congrArg (fun α : OrderPreservingChain n ↦
      (α.1.unop (chainElem (j + 1) (by omega) (by omega))).1) h
    rw [coe_muTrans_apply, coe_muTrans_apply, coe_chainElem] at hval; split_ifs at hval <;> omega

/-- The transformation $\rho_i \in \mathcal{O}_n$ ($3 \le i \le n - 2$) sending $1, 2 \mapsto 1$,
$i, i + 1 \mapsto i + 1$, $n \mapsto n - 1$, and fixing all other elements of $X_n$. -/
@[expose] def rhoTrans {n : ℕ} (i : ℕ) (hi3 : 3 ≤ i) (hin : i ≤ n - 2) : OrderPreservingChain n :=
  mkChainTrans
    (fun x ↦ if x ≤ 2 then 1 else if x = i then i + 1 else if x = n then n - 1 else x)
    (fun x hx1 hxn ↦ by split_ifs <;> omega) (fun x y hx1 _ hxy ↦ by split_ifs <;> omega)

lemma rhoTrans_def {n : ℕ} (i : ℕ) (hi3 : 3 ≤ i) (hin : i ≤ n - 2) (x : Chain n) :
    ((rhoTrans i hi3 hin).1.unop x).1 =
      if x.1 ≤ 2 then 1 else if x.1 = i then i + 1 else if x.1 = n then n - 1 else x.1 := rfl

@[simp, grind =] lemma coe_rhoTrans_apply {n : ℕ} (i : ℕ) (hi3 : 3 ≤ i) (hin : i ≤ n - 2)
    (x : Chain n) :
    ((rhoTrans i hi3 hin).1.unop x).1 =
      if x.1 ≤ 2 then 1 else if x.1 = i then i + 1 else if x.1 = n then n - 1 else x.1 := rfl

/-- Every $\rho_i$ ($3 \le i \le n - 2$) belongs to $\mathsf{Z}_1$. -/
theorem rhoTrans_mem_twoSidedZeroDivisorSet_first {n : ℕ} (i : ℕ) (hi3 : 3 ≤ i)
    (hin : i ≤ n - 2) :
    rhoTrans i hi3 hin ∈ twoSidedZeroDivisorSet (firstElem (by omega : 1 ≤ n)) := by
  rw [mem_twoSidedZeroDivisorSet_first_iff (by omega : 2 ≤ n)]
  refine ⟨Subtype.ext (by simp), Subtype.ext (by simp), fun ⟨x, hx⟩ ↦ ?_⟩
  have hval := congrArg Subtype.val hx
  rw [coe_rhoTrans_apply, coe_lastElem] at hval; have := x.2.2; split_ifs at hval <;> omega

/-- No $\rho_i$ ($3 \le i \le n - 2$) is order-decreasing, since $i\rho_i = i + 1 > i$. -/
theorem not_isOrderDecreasing_rhoTrans {n : ℕ} (i : ℕ) (hi3 : 3 ≤ i) (hin : i ≤ n - 2) :
    ¬ IsOrderDecreasing (rhoTrans i hi3 hin) := by
  rw [isOrderDecreasing_iff]; push Not
  refine ⟨chainElem i (by omega) (by omega), ?_⟩
  change i < ((rhoTrans i hi3 hin).1.unop (chainElem i (by omega) (by omega))).1
  rw [coe_rhoTrans_apply, coe_chainElem]; split_ifs <;> omega

/-- Distinct indices $3 \le i, j \le n - 2$ determine distinct transformations $\rho_i$. -/
theorem rhoTrans_eq_iff {n : ℕ} {i j : ℕ} (hi3 : 3 ≤ i) (hin : i ≤ n - 2)
    (hj3 : 3 ≤ j) (hjn : j ≤ n - 2) :
    rhoTrans i hi3 hin = rhoTrans j hj3 hjn ↔ i = j := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; rfl⟩
  have hval := congrArg (fun α : OrderPreservingChain n ↦
    (α.1.unop (chainElem i (by omega) (by omega))).1) h
  rw [coe_rhoTrans_apply, coe_rhoTrans_apply, coe_chainElem] at hval
  repeat' split_ifs at hval <;> omega

/-- The transformation $\tau_i \in \mathcal{O}_n$ ($3 \le i \le n - 1$) sending $1, 2 \mapsto 1$,
$x \mapsto x - 1$ for $3 \le x \le i$, $x \mapsto x$ for $i + 1 \le x \le n - 1$, and
$n \mapsto n - 1$. -/
@[expose] def tauTrans {n : ℕ} (i : ℕ) (hi3 : 3 ≤ i) (hin : i ≤ n - 1) : OrderPreservingChain n :=
  mkChainTrans (fun x ↦ if x ≤ 2 then 1 else if x ≤ i then x - 1 else if x = n then n - 1 else x)
    (fun x hx1 hxn ↦ by split_ifs <;> omega) (fun x y hx1 _ hxy ↦ by split_ifs <;> omega)

lemma tauTrans_def {n : ℕ} (i : ℕ) (hi3 : 3 ≤ i) (hin : i ≤ n - 1) (x : Chain n) :
    ((tauTrans i hi3 hin).1.unop x).1 =
      if x.1 ≤ 2 then 1 else if x.1 ≤ i then x.1 - 1 else if x.1 = n then n - 1 else x.1 := rfl

@[simp, grind =] lemma coe_tauTrans_apply {n : ℕ} (i : ℕ) (hi3 : 3 ≤ i) (hin : i ≤ n - 1)
    (x : Chain n) :
    ((tauTrans i hi3 hin).1.unop x).1 =
      if x.1 ≤ 2 then 1 else if x.1 ≤ i then x.1 - 1 else if x.1 = n then n - 1 else x.1 := rfl

/-- Every $\tau_i$ ($3 \le i \le n - 1$) belongs to $\mathsf{Z}_1$. -/
theorem tauTrans_mem_twoSidedZeroDivisorSet_first {n : ℕ} (i : ℕ) (hi3 : 3 ≤ i)
    (hin : i ≤ n - 1) :
    tauTrans i hi3 hin ∈ twoSidedZeroDivisorSet (firstElem (by omega : 1 ≤ n)) := by
  rw [mem_twoSidedZeroDivisorSet_first_iff (by omega : 2 ≤ n)]
  refine ⟨Subtype.ext (by simp), Subtype.ext (by simp), fun ⟨x, hx⟩ ↦ ?_⟩
  have hval := congrArg Subtype.val hx
  rw [coe_tauTrans_apply, coe_lastElem] at hval; have := x.2.2; split_ifs at hval <;> omega

/-- Every $\tau_i$ ($3 \le i \le n - 1$) is order-decreasing. -/
theorem isOrderDecreasing_tauTrans {n : ℕ} (i : ℕ) (hi3 : 3 ≤ i) (hin : i ≤ n - 1) :
    IsOrderDecreasing (tauTrans i hi3 hin) := by
  rw [isOrderDecreasing_iff]; intro x; change ((tauTrans i hi3 hin).1.unop x).1 ≤ x.1
  rw [coe_tauTrans_apply]; have := x.2.1; split_ifs <;> omega

/-- Coincidence $\tau_{n - 1} = \gamma_1$ for $4 \le n$. -/
theorem tauTrans_pred_eq_gammaTrans_one {n : ℕ} (hn : 4 ≤ n) :
    tauTrans (n - 1) (by omega) le_rfl = gammaTrans 1 le_rfl (by omega) := by
  refine orderPreservingChain_ext fun x ↦ Subtype.ext ?_
  rw [coe_tauTrans_apply, coe_gammaTrans_apply]
  have := x.2.1; have := x.2.2; split_ifs <;> omega

/-- Distinct indices $3 \le i, j \le n - 1$ determine distinct transformations $\tau_i$. -/
theorem tauTrans_eq_iff {n : ℕ} {i j : ℕ} (hi3 : 3 ≤ i) (hin : i ≤ n - 1)
    (hj3 : 3 ≤ j) (hjn : j ≤ n - 1) :
    tauTrans i hi3 hin = tauTrans j hj3 hjn ↔ i = j := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; rfl⟩
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · have hval := congrArg (fun α : OrderPreservingChain n ↦
      (α.1.unop (chainElem j (by omega) (by omega))).1) h
    rw [coe_tauTrans_apply, coe_tauTrans_apply, coe_chainElem] at hval; split_ifs at hval <;> omega
  · rfl
  · have hval := congrArg (fun α : OrderPreservingChain n ↦
      (α.1.unop (chainElem i (by omega) (by omega))).1) h
    rw [coe_tauTrans_apply, coe_tauTrans_apply, coe_chainElem] at hval; split_ifs at hval <;> omega

/-! ### 2. Duality and Small Cases $n = 3, 4$ -/

/-- Duality preserves rank between $\mathsf{Z}_1$ and $\mathsf{Z}_n$ for $2 \le n$. -/
theorem semigroupRank_twoSidedZeroDivisorSubsemigroupFirst_eq_last {n : ℕ} (hn : 2 ≤ n) :
    semigroupRank (twoSidedZeroDivisorSubsemigroupFirst hn) =
      semigroupRank (twoSidedZeroDivisorSubsemigroupLast hn) :=
  MulEquiv.semigroupRank_eq (twoSidedZeroDivisorFirstLastEquiv hn)

/-- For $n = 3$, $\mathsf{Z}_1$ consists of $\pi_1 = (1, 1, 1)$ and $\gamma_1 = (1, 1, 2)$. -/
theorem twoSidedZeroDivisorSet_first_three :
    twoSidedZeroDivisorSet (firstElem (by decide : 1 ≤ 3)) =
      {constTrans (firstElem (by decide : 1 ≤ 3)),
        gammaTrans 1 (by decide) (by decide : 1 ≤ 3 - 1)} := by
  ext α; rw [mem_twoSidedZeroDivisorSet_first_iff (by decide : 2 ≤ 3), Set.mem_insert_iff,
    Set.mem_singleton_iff]
  refine ⟨fun ⟨h1, h2, hnot⟩ ↦ ?_, ?_⟩
  · let t : Chain 3 := thirdElem (by decide : 3 ≤ 3)
    have hlt3 : (α.1.unop t).1 < 3 := lt_of_le_of_ne (α.1.unop t).2.2 fun heq ↦
      hnot ⟨t, Subtype.ext heq⟩
    have hv : ∀ x : Chain 3, (x.1 = 1 → (α.1.unop x).1 = 1) ∧ (x.1 = 2 → (α.1.unop x).1 = 1) ∧
        (x.1 = 3 → (α.1.unop x).1 = (α.1.unop t).1) := fun x ↦
      ⟨fun hx ↦ by rw [(Subtype.ext hx : x = firstElem (by decide)), h1]; rfl,
       fun hx ↦ by rw [(Subtype.ext hx : x = secondElem (by decide)), h2]; rfl,
       fun hx ↦ by rw [(Subtype.ext hx : x = t)]⟩
    have := (α.1.unop t).2.1
    rcases (by omega : (α.1.unop t).1 = 1 ∨ (α.1.unop t).1 = 2) with h3 | h3
    · exact Or.inl (eq_constTrans_iff.mpr fun x ↦ Subtype.ext (by
        have := x.2.1; have := x.2.2; have := hv x; simp only [coe_firstElem]; omega))
    · exact Or.inr (orderPreservingChain_ext fun x ↦ Subtype.ext (by
        rw [coe_gammaTrans_apply]; have := x.2.1; have := x.2.2; have := hv x
        split_ifs <;> omega))
  · rintro (rfl | rfl)
    · refine ⟨rfl, rfl, fun ⟨x, hx⟩ ↦ ?_⟩; have := congrArg Subtype.val hx; simp at this
    · refine ⟨Subtype.ext (by simp), Subtype.ext (by simp), fun ⟨x, hx⟩ ↦ ?_⟩
      have hval := congrArg Subtype.val hx
      rw [coe_gammaTrans_apply, coe_lastElem] at hval; have := x.2.2; split_ifs at hval <;> omega

/-- For $n = 3$, the rank of $\mathsf{Z}_1$ equals $1$. -/
theorem semigroupRank_twoSidedZeroDivisorSubsemigroupFirst_three :
    semigroupRank (twoSidedZeroDivisorSubsemigroupFirst (by decide : 2 ≤ 3)) = 1 := by
  let S3 := twoSidedZeroDivisorSubsemigroupFirst (by decide : 2 ≤ 3)
  let g1 : S3 := ⟨gammaTrans 1 (by decide) (by decide : 1 ≤ 3 - 1),
    (mem_zOne_iff (by decide)).mpr (by rw [twoSidedZeroDivisorSet_first_three]; exact Or.inr rfl)⟩
  have hgen : IsGeneratingSet ({g1} : Set S3) := isGeneratingSet_iff_forall_mem.mpr fun ⟨α, hα⟩ ↦ by
    have hα' : α ∈ twoSidedZeroDivisorSet (firstElem (by decide : 1 ≤ 3)) := hα
    rw [twoSidedZeroDivisorSet_first_three] at hα'
    rcases hα' with rfl | rfl
    · have hsq : g1 * g1 = ⟨constTrans (firstElem (by decide : 1 ≤ 3)), hα⟩ :=
        Subtype.ext (orderPreservingChain_ext fun x ↦ Subtype.ext (by
          have := x.2.1; have := x.2.2; change ((g1.1 * g1.1).1.unop x).1 = 1
          rw [mul_apply_chain, coe_gammaTrans_apply, coe_gammaTrans_apply]
          repeat' split_ifs <;> omega))
      exact hsq ▸ mul_mem (Subsemigroup.subset_closure (Set.mem_singleton g1))
        (Subsemigroup.subset_closure (Set.mem_singleton g1))
    · exact Subsemigroup.subset_closure (Set.mem_singleton g1)
  have hle := semigroupRank_le_of_isGeneratingSet hgen; rw [Set.ncard_singleton] at hle
  exact le_antisymm hle (@semigroupRank_pos S3 _ _ ⟨g1⟩)

/-- For $n = 3$, the rank of $\mathsf{Z}_3$ equals $1$. -/
theorem semigroupRank_twoSidedZeroDivisorSubsemigroupLast_three :
    semigroupRank (twoSidedZeroDivisorSubsemigroupLast (by decide : 2 ≤ 3)) = 1 := by
  rw [← semigroupRank_twoSidedZeroDivisorSubsemigroupFirst_eq_last (by decide : 2 ≤ 3),
    semigroupRank_twoSidedZeroDivisorSubsemigroupFirst_three]

/-- For $n = 4$, the rank of $\mathsf{Z}_1$ equals $2$ (generated by $\{\gamma_1, \mu_3\}$). -/
theorem semigroupRank_twoSidedZeroDivisorSubsemigroupFirst_four :
    semigroupRank (twoSidedZeroDivisorSubsemigroupFirst (by decide : 2 ≤ 4)) = 2 := by
  let S4 := twoSidedZeroDivisorSubsemigroupFirst (by decide : 2 ≤ 4)
  have hg1_mem : gammaTrans 1 (by decide) (by decide : 1 ≤ 4 - 1) ∈
      twoSidedZeroDivisorSet (firstElem (by decide : 1 ≤ 4)) := by
    rw [← tauTrans_pred_eq_gammaTrans_one (by decide : 4 ≤ 4)]
    exact tauTrans_mem_twoSidedZeroDivisorSet_first 3 (by decide) (by decide)
  let g1 : S4 := ⟨gammaTrans 1 (by decide) (by decide), (mem_zOne_iff (by decide)).mpr hg1_mem⟩
  let m3 : S4 := ⟨muTrans 3 (by decide) (by decide : 3 ≤ 4 - 1),
    (mem_zOne_iff (by decide)).mpr
      (muTrans_mem_twoSidedZeroDivisorSet_first 3 (by decide) (by decide))⟩
  have hne : g1 ≠ m3 := fun h ↦ by
    have hval := congrArg (fun u : S4 ↦ (u.1.1.unop (thirdElem (by decide : 3 ≤ 4))).1) h
    dsimp only [g1, m3] at hval
    rw [coe_gammaTrans_apply, coe_muTrans_apply, coe_thirdElem] at hval; norm_num at hval
  have hgen : IsGeneratingSet ({g1, m3} : Set S4) := by
    rw [isGeneratingSet_iff_forall_mem]; rintro ⟨α, hα⟩
    obtain ⟨h1, h2, hnot⟩ := (mem_twoSidedZeroDivisorSet_first_iff (by decide : 2 ≤ 4)).mp hα
    let x3 : Chain 4 := thirdElem (by decide : 3 ≤ 4)
    let x4 : Chain 4 := lastElem (by decide : 1 ≤ 4)
    have h4lt : (α.1.unop x4).1 ≤ 3 := by
      have := (α.1.unop x4).2.2
      have : (α.1.unop x4).1 ≠ 4 := fun h ↦ hnot ⟨x4, Subtype.ext h⟩; omega
    have h3le4 : (α.1.unop x3).1 ≤ (α.1.unop x4).1 := α.2 (by change 3 ≤ 4; omega)
    have h3ge1 : 1 ≤ (α.1.unop x3).1 := (α.1.unop x3).2.1
    have hg1_in : g1 ∈ Subsemigroup.closure ({g1, m3} : Set S4) :=
      Subsemigroup.subset_closure (Set.mem_insert g1 {m3})
    have hm3_in : m3 ∈ Subsemigroup.closure ({g1, m3} : Set S4) :=
      Subsemigroup.subset_closure (Set.mem_insert_of_mem g1 rfl)
    have hmk : ∀ (y : S4), (y.1.1.unop x3).1 = (α.1.unop x3).1 →
        (y.1.1.unop x4).1 = (α.1.unop x4).1 → y = ⟨α, hα⟩ := fun y hy3 hy4 ↦ by
      obtain ⟨hy1, hy2, _⟩ := (mem_twoSidedZeroDivisorSet_first_iff (by decide : 2 ≤ 4)).mp y.2
      refine Subtype.ext (orderPreservingChain_ext fun x ↦ Subtype.ext (by
        have := x.2.1; have := x.2.2
        rcases (by omega : x.1 = 1 ∨ x.1 = 2 ∨ x.1 = 3 ∨ x.1 = 4) with h | h | h | h
        · rw [(Subtype.ext h : x = firstElem (by decide)), hy1, h1]
        · rw [(Subtype.ext h : x = secondElem (by decide)), hy2, h2]
        · rw [(Subtype.ext h : x = x3)]; omega
        · rw [(Subtype.ext h : x = x4)]; omega))
    rcases (by omega :
        ((α.1.unop x3).1 = 1 ∧ (α.1.unop x4).1 = 1) ∨
        ((α.1.unop x3).1 = 1 ∧ (α.1.unop x4).1 = 2) ∨
        ((α.1.unop x3).1 = 1 ∧ (α.1.unop x4).1 = 3) ∨
        ((α.1.unop x3).1 = 2 ∧ (α.1.unop x4).1 = 2) ∨
        ((α.1.unop x3).1 = 2 ∧ (α.1.unop x4).1 = 3) ∨
        ((α.1.unop x3).1 = 3 ∧ (α.1.unop x4).1 = 3)) with
      ⟨c3, c4⟩ | ⟨c3, c4⟩ | ⟨c3, c4⟩ | ⟨c3, c4⟩ | ⟨c3, c4⟩ | ⟨c3, c4⟩
    · dsimp only [x3, x4] at c3 c4
      refine hmk (g1 * (g1 * g1)) ?_ ?_ ▸ mul_mem hg1_in (mul_mem hg1_in hg1_in) <;>
        (change ((g1.1 * (g1.1 * g1.1)).1.unop _).1 = _; dsimp only [g1, x3, x4]
         simp only [mul_apply_chain, coe_gammaTrans_apply, coe_thirdElem, coe_lastElem]
         norm_num; omega)
    · dsimp only [x3, x4] at c3 c4
      refine hmk (g1 * g1) ?_ ?_ ▸ mul_mem hg1_in hg1_in <;>
        (change ((g1.1 * g1.1).1.unop _).1 = _; dsimp only [g1, x3, x4]
         simp only [mul_apply_chain, coe_gammaTrans_apply, coe_thirdElem, coe_lastElem]
         norm_num; omega)
    · dsimp only [x3, x4] at c3 c4
      refine hmk (g1 * m3) ?_ ?_ ▸ mul_mem hg1_in hm3_in <;>
        (change ((g1.1 * m3.1).1.unop _).1 = _; dsimp only [g1, m3, x3, x4]
         simp only [mul_apply_chain, coe_muTrans_apply, coe_gammaTrans_apply,
           coe_thirdElem, coe_lastElem]; norm_num; omega)
    · dsimp only [x3, x4] at c3 c4
      refine hmk (m3 * g1) ?_ ?_ ▸ mul_mem hm3_in hg1_in <;>
        (change ((m3.1 * g1.1).1.unop _).1 = _; dsimp only [g1, m3, x3, x4]
         simp only [mul_apply_chain, coe_gammaTrans_apply, coe_muTrans_apply,
           coe_thirdElem, coe_lastElem]; norm_num; omega)
    · dsimp only [x3, x4] at c3 c4
      refine hmk g1 ?_ ?_ ▸ hg1_in <;>
        (change ((gammaTrans 1 (by decide) (by decide : 1 ≤ 4 - 1)).1.unop _).1 = _
         dsimp only [x3, x4]; simp only [coe_gammaTrans_apply, coe_thirdElem, coe_lastElem]
         norm_num; omega)
    · dsimp only [x3, x4] at c3 c4
      refine hmk m3 ?_ ?_ ▸ hm3_in <;>
        (change ((muTrans 3 (by decide) (by decide : 3 ≤ 4 - 1)).1.unop _).1 = _
         dsimp only [x3, x4]; simp only [coe_muTrans_apply, coe_thirdElem, coe_lastElem]
         norm_num; omega)
  refine (semigroupRank_eq_of_isGeneratingSet_of_forall_le hgen fun B hB ↦ ?_).trans
    (Set.ncard_pair hne)
  by_contra! hlt
  have hcard1 : B.ncard = 1 := by
    have := @semigroupRank_pos S4 _ _ ⟨g1⟩
    have := semigroupRank_le_of_isGeneratingSet hB
    have hpair := Set.ncard_pair hne; omega
  obtain ⟨g, rfl⟩ := Set.ncard_eq_one.mp hcard1
  have hcomm := isCommutative_of_isGeneratingSet_singleton hB g1 m3
  have hval := congrArg (fun u : S4 ↦ (u.1.1.unop (lastElem (by decide : 1 ≤ 4))).1) hcomm
  change ((g1.1 * m3.1).1.unop (lastElem (by decide : 1 ≤ 4))).1 =
    ((m3.1 * g1.1).1.unop (lastElem (by decide : 1 ≤ 4))).1 at hval
  rw [mul_apply_chain, mul_apply_chain, coe_muTrans_apply, coe_gammaTrans_apply,
    coe_gammaTrans_apply, coe_muTrans_apply, coe_lastElem] at hval
  norm_num at hval

/-- For $n = 4$, the rank of $\mathsf{Z}_4$ equals $2$. -/
theorem semigroupRank_twoSidedZeroDivisorSubsemigroupLast_four :
    semigroupRank (twoSidedZeroDivisorSubsemigroupLast (by decide : 2 ≤ 4)) = 2 := by
  rw [← semigroupRank_twoSidedZeroDivisorSubsemigroupFirst_eq_last (by decide : 2 ≤ 4),
    semigroupRank_twoSidedZeroDivisorSubsemigroupFirst_four]

/-! ### 3. Sets $H, K, M$, Subsemigroup $\mathsf{Z}_1^*$, and Corollary 12 -/

private def idChainTrans (n : ℕ) : OrderPreservingChain n :=
  mkChainTrans (fun x ↦ x) (fun _ hx1 hxn ↦ ⟨hx1, hxn⟩) (fun _ _ _ _ h ↦ h)

/-- The generator set $H = \{\mu_i : 3 \le i \le n - 1\} \subseteq \mathsf{Z}_1$. -/
@[expose] def hGenSet (n : ℕ) : Set (OrderPreservingChain n) :=
  {α | ∃ (i : ℕ) (hi3 : 3 ≤ i) (hin : i ≤ n - 1), α = muTrans i hi3 hin}

lemma hGenSet_def (n : ℕ) :
    hGenSet n = {α | ∃ (i : ℕ) (hi3 : 3 ≤ i) (hin : i ≤ n - 1), α = muTrans i hi3 hin} := rfl

@[simp, grind =] lemma mem_hGenSet_iff {n : ℕ} {α : OrderPreservingChain n} :
    α ∈ hGenSet n ↔ ∃ (i : ℕ) (hi3 : 3 ≤ i) (hin : i ≤ n - 1), α = muTrans i hi3 hin := Iff.rfl

/-- Every element of `hGenSet n` belongs to $\mathsf{Z}_1$. -/
theorem hGenSet_subset_twoSidedZeroDivisorSet_first {n : ℕ} (hn : 1 ≤ n) :
    hGenSet n ⊆ twoSidedZeroDivisorSet (firstElem hn) :=
  fun _ ⟨i, hi3, hin, h⟩ ↦ h ▸ muTrans_mem_twoSidedZeroDivisorSet_first i hi3 hin

/-- Cardinality of $H$: $\lvert H \rvert = n - 3$. -/
theorem ncard_hGenSet (n : ℕ) : (hGenSet n).ncard = n - 3 := by
  rw [hGenSet_def, ncard_indexed_icc (idChainTrans n) 3 (n - 1) muTrans
    (fun i j hi1 hi2 hj1 hj2 h ↦ (muTrans_eq_iff hi1 hi2 hj1 hj2).mp h)]; split_ifs <;> omega

/-- The generator set $K = \{\rho_i : 3 \le i \le n - 2\} \subseteq \mathsf{Z}_1$. -/
@[expose] def kGenSet (n : ℕ) : Set (OrderPreservingChain n) :=
  {α | ∃ (i : ℕ) (hi3 : 3 ≤ i) (hin : i ≤ n - 2), α = rhoTrans i hi3 hin}

lemma kGenSet_def (n : ℕ) :
    kGenSet n = {α | ∃ (i : ℕ) (hi3 : 3 ≤ i) (hin : i ≤ n - 2), α = rhoTrans i hi3 hin} := rfl

@[simp, grind =] lemma mem_kGenSet_iff {n : ℕ} {α : OrderPreservingChain n} :
    α ∈ kGenSet n ↔ ∃ (i : ℕ) (hi3 : 3 ≤ i) (hin : i ≤ n - 2), α = rhoTrans i hi3 hin := Iff.rfl

/-- Every element of `kGenSet n` belongs to $\mathsf{Z}_1$. -/
theorem kGenSet_subset_twoSidedZeroDivisorSet_first {n : ℕ} (hn : 1 ≤ n) :
    kGenSet n ⊆ twoSidedZeroDivisorSet (firstElem hn) :=
  fun _ ⟨i, hi3, hin, h⟩ ↦ h ▸ rhoTrans_mem_twoSidedZeroDivisorSet_first i hi3 hin

/-- Cardinality of $K$: $\lvert K \rvert = n - 4$. -/
theorem ncard_kGenSet (n : ℕ) : (kGenSet n).ncard = n - 4 := by
  rw [kGenSet_def, ncard_indexed_icc (idChainTrans n) 3 (n - 2) rhoTrans
    (fun i j hi1 hi2 hj1 hj2 h ↦ (rhoTrans_eq_iff hi1 hi2 hj1 hj2).mp h)]; split_ifs <;> omega

/-- The generator set $M = \{\tau_i : 3 \le i \le n - 1\} \subseteq \mathsf{Z}_1$. -/
@[expose] def mGenSet (n : ℕ) : Set (OrderPreservingChain n) :=
  {α | ∃ (i : ℕ) (hi3 : 3 ≤ i) (hin : i ≤ n - 1), α = tauTrans i hi3 hin}

lemma mGenSet_def (n : ℕ) :
    mGenSet n = {α | ∃ (i : ℕ) (hi3 : 3 ≤ i) (hin : i ≤ n - 1), α = tauTrans i hi3 hin} := rfl

@[simp, grind =] lemma mem_mGenSet_iff {n : ℕ} {α : OrderPreservingChain n} :
    α ∈ mGenSet n ↔ ∃ (i : ℕ) (hi3 : 3 ≤ i) (hin : i ≤ n - 1), α = tauTrans i hi3 hin := Iff.rfl

/-- Every element of `mGenSet n` belongs to $\mathsf{Z}_1$. -/
theorem mGenSet_subset_twoSidedZeroDivisorSet_first {n : ℕ} (hn : 1 ≤ n) :
    mGenSet n ⊆ twoSidedZeroDivisorSet (firstElem hn) :=
  fun _ ⟨i, hi3, hin, h⟩ ↦ h ▸ tauTrans_mem_twoSidedZeroDivisorSet_first i hi3 hin

/-- Cardinality of $M$: $\lvert M \rvert = n - 3$. -/
theorem ncard_mGenSet (n : ℕ) : (mGenSet n).ncard = n - 3 := by
  rw [mGenSet_def, ncard_indexed_icc (idChainTrans n) 3 (n - 1) tauTrans
    (fun i j hi1 hi2 hj1 hj2 h ↦ (tauTrans_eq_iff hi1 hi2 hj1 hj2).mp h)]; split_ifs <;> omega

/-- The sets $H$ and $M$ are disjoint for every $n$. -/
theorem disjoint_hGenSet_mGenSet (n : ℕ) : Disjoint (hGenSet n) (mGenSet n) := by
  rw [Set.disjoint_left]; rintro _ ⟨i, hi3, hin, rfl⟩ ⟨j, hj3, hjn, h⟩
  have hval := congrArg (fun α : OrderPreservingChain n ↦
    (α.1.unop (thirdElem (by omega : 3 ≤ n))).1) h
  rw [coe_muTrans_apply, coe_tauTrans_apply, coe_thirdElem] at hval; split_ifs at hval <;> omega

/-- The sets $H$ and $K$ are disjoint for every $n$. -/
theorem disjoint_hGenSet_kGenSet (n : ℕ) : Disjoint (hGenSet n) (kGenSet n) :=
  Set.disjoint_left.mpr fun _ ⟨i, hi3, hin, h₁⟩ ⟨j, hj3, hjn, h₂⟩ ↦
    not_isOrderDecreasing_rhoTrans j hj3 hjn
      ((h₁.symm.trans h₂) ▸ isOrderDecreasing_muTrans i hi3 hin)

/-- The sets $K$ and $M$ are disjoint for every $n$. -/
theorem disjoint_kGenSet_mGenSet (n : ℕ) : Disjoint (kGenSet n) (mGenSet n) :=
  Set.disjoint_left.mpr fun _ ⟨i, hi3, hin, h₁⟩ ⟨j, hj3, hjn, h₂⟩ ↦
    not_isOrderDecreasing_rhoTrans i hi3 hin
      ((h₁.symm.trans h₂) ▸ isOrderDecreasing_tauTrans j hj3 hjn)

/-- The subsemigroup $\mathsf{Z}_1^* = \{\alpha \in \mathsf{Z}_1 : 3\alpha \ge 3\}$ ($5 \le n$). -/
@[expose] def zOneStarSubsemigroup {n : ℕ} (hn : 5 ≤ n) :
    Subsemigroup (OrderPreservingChain n) where
  carrier := {α ∈ twoSidedZeroDivisorSet (firstElem (by omega : 1 ≤ n)) |
    thirdElem (by omega : 3 ≤ n) ≤ α.1.unop (thirdElem (by omega : 3 ≤ n))}
  mul_mem' {α β} hα hβ :=
    ⟨(twoSidedZeroDivisorSubsemigroupFirst (by omega)).mul_mem hα.1 hβ.1,
      by rw [mul_apply_chain]; exact hβ.2.trans (β.2 hα.2)⟩

lemma zOneStarSubsemigroup_def {n : ℕ} (hn : 5 ≤ n) :
    (zOneStarSubsemigroup hn : Set (OrderPreservingChain n)) =
      {α ∈ twoSidedZeroDivisorSet (firstElem (by omega : 1 ≤ n)) |
        thirdElem (by omega : 3 ≤ n) ≤ α.1.unop (thirdElem (by omega : 3 ≤ n))} := rfl

@[simp, grind =] lemma coe_zOneStarSubsemigroup {n : ℕ} (hn : 5 ≤ n) :
    (zOneStarSubsemigroup hn : Set (OrderPreservingChain n)) =
      {α ∈ twoSidedZeroDivisorSet (firstElem (by omega : 1 ≤ n)) |
        thirdElem (by omega : 3 ≤ n) ≤ α.1.unop (thirdElem (by omega : 3 ≤ n))} := rfl

lemma mem_zOneStarSubsemigroup_iff {n : ℕ} (hn : 5 ≤ n) {α : OrderPreservingChain n} :
    α ∈ zOneStarSubsemigroup hn ↔
      α ∈ twoSidedZeroDivisorSet (firstElem (by omega : 1 ≤ n)) ∧
        thirdElem (by omega : 3 ≤ n) ≤ α.1.unop (thirdElem (by omega : 3 ≤ n)) := Iff.rfl

/-- Pointwise evaluation characterization of membership in $\mathsf{Z}_1^*$ for $5 \le n$. -/
theorem mem_zOneStarSubsemigroup_iff_apply {n : ℕ} (hn : 5 ≤ n) {α : OrderPreservingChain n} :
    α ∈ zOneStarSubsemigroup hn ↔
      α.1.unop (firstElem (by omega : 1 ≤ n)) = firstElem (by omega : 1 ≤ n) ∧
        α.1.unop (secondElem (by omega : 2 ≤ n)) = firstElem (by omega : 1 ≤ n) ∧
        lastElem (by omega : 1 ≤ n) ∉ imSet α ∧
        3 ≤ (α.1.unop (thirdElem (by omega : 3 ≤ n))).1 := by
  rw [mem_zOneStarSubsemigroup_iff, mem_twoSidedZeroDivisorSet_first_iff (by omega : 2 ≤ n)]
  exact ⟨fun ⟨⟨h1, h2, hnot⟩, h3⟩ ↦ ⟨h1, h2, hnot, h3⟩,
    fun ⟨h1, h2, hnot, h3⟩ ↦ ⟨⟨h1, h2, hnot⟩, h3⟩⟩

/-- Inclusion $H \subseteq \mathsf{Z}_1^*$ for $5 \le n$. -/
theorem hGenSet_subset_zOneStarSubsemigroup {n : ℕ} (hn : 5 ≤ n) :
    hGenSet n ⊆ (zOneStarSubsemigroup hn : Set (OrderPreservingChain n)) := by
  rintro _ ⟨i, hi3, hin, rfl⟩
  refine ⟨muTrans_mem_twoSidedZeroDivisorSet_first i hi3 hin, ?_⟩
  change 3 ≤ ((muTrans i hi3 hin).1.unop (thirdElem (by omega : 3 ≤ n))).1
  rw [coe_muTrans_apply, coe_thirdElem]; split_ifs <;> omega

/-- Inclusion $K \subseteq \mathsf{Z}_1^*$ for $5 \le n$. -/
theorem kGenSet_subset_zOneStarSubsemigroup {n : ℕ} (hn : 5 ≤ n) :
    kGenSet n ⊆ (zOneStarSubsemigroup hn : Set (OrderPreservingChain n)) := by
  rintro _ ⟨i, hi3, hin, rfl⟩
  refine ⟨rhoTrans_mem_twoSidedZeroDivisorSet_first i hi3 hin, ?_⟩
  change 3 ≤ ((rhoTrans i hi3 hin).1.unop (thirdElem (by omega : 3 ≤ n))).1
  rw [coe_rhoTrans_apply, coe_thirdElem]; split_ifs <;> omega

/-- Shift isomorphism $\phi : \mathsf{Z}_1^* \simeq^* \mathsf{L}_{1, n-2}$ ($5 \le n$) sending
$\alpha \in \mathsf{Z}_1^*$ to $x \mapsto (x + 2)\alpha - 2$. -/
@[expose] def zOneStarMulEquiv {n : ℕ} (hn : 5 ≤ n) :
    zOneStarSubsemigroup hn ≃* leftZeroDivisorSubsemigroup (firstElem (by omega : 1 ≤ n - 2)) where
  toFun α :=
    ⟨rOneStarMulEquiv (by omega : 4 ≤ n) ⟨α.1, α.2.1.2, α.2.2⟩, by
      rw [mem_leftZeroDivisorSubsemigroup_iff, mem_leftZeroDivisorSet_first_iff (by omega)]
      obtain ⟨_, _, hnot, h3⟩ := (mem_zOneStarSubsemigroup_iff_apply hn).mp α.2
      rintro ⟨x, hx⟩
      have hval := congrArg Subtype.val hx
      rw [coe_rOneStarMulEquiv_apply, coe_lastElem] at hval
      have h3le : 3 ≤ (α.1.1.unop (chainElem (x.1 + 2) (by omega) (by have := x.2.2; omega))).1 :=
        h3.trans (α.1.2 (by change 3 ≤ x.1 + 2; have := x.2.1; omega))
      change (α.1.1.unop (chainElem (x.1 + 2) (by omega) (by have := x.2.2; omega))).1 - 2 =
        n - 2 at hval
      exact hnot ⟨chainElem (x.1 + 2) (by omega) (by have := x.2.2; omega),
        Subtype.ext (by rw [coe_lastElem]; omega)⟩⟩
  invFun β :=
    ⟨((rOneStarMulEquiv (by omega : 4 ≤ n)).symm β.1).1, by
      have hmemR := ((rOneStarMulEquiv (by omega : 4 ≤ n)).symm β.1).2
      obtain ⟨h1, h2, h3⟩ := (mem_rOneStarSubsemigroup_iff_apply (by omega : 4 ≤ n)).mp hmemR
      have hnot_sub := (mem_leftZeroDivisorSet_first_iff (by omega : 2 ≤ n - 2)).mp β.2
      refine (mem_zOneStarSubsemigroup_iff_apply hn).mpr ⟨h1, h2, ?_, h3⟩
      rintro ⟨y, hy⟩
      have hval := congrArg Subtype.val hy
      rw [coe_rOneStarMulEquiv_symm_apply, coe_lastElem] at hval
      split_ifs at hval with hy2
      · omega
      · exact hnot_sub ⟨chainElem (y.1 - 2) (by omega) (by have := y.2.2; omega),
          Subtype.ext (by rw [coe_lastElem]; omega)⟩⟩
  left_inv α := Subtype.ext (congrArg Subtype.val
    ((rOneStarMulEquiv (by omega : 4 ≤ n)).left_inv ⟨α.1, α.2.1.2, α.2.2⟩) :
      ((rOneStarMulEquiv (by omega : 4 ≤ n)).symm
        ((rOneStarMulEquiv (by omega : 4 ≤ n)) ⟨α.1, α.2.1.2, α.2.2⟩)).1 = α.1)
  right_inv β := Subtype.ext ((rOneStarMulEquiv (by omega : 4 ≤ n)).right_inv β.1)
  map_mul' α₁ α₂ := Subtype.ext (map_mul (rOneStarMulEquiv (by omega : 4 ≤ n))
    ⟨α₁.1, α₁.2.1.2, α₁.2.2⟩ ⟨α₂.1, α₂.2.1.2, α₂.2.2⟩)

lemma zOneStarMulEquiv_def {n : ℕ} (hn : 5 ≤ n) (α : zOneStarSubsemigroup hn)
    (x : Chain (n - 2)) :
    ((zOneStarMulEquiv hn α).1.1.unop x).1 =
      (α.1.1.unop (chainElem (x.1 + 2) (by omega) (by have := x.2.2; omega))).1 - 2 :=
  coe_rOneStarMulEquiv_apply (by omega : 4 ≤ n) ⟨α.1, α.2.1.2, α.2.2⟩ x

@[simp, grind =] lemma coe_zOneStarMulEquiv_apply {n : ℕ} (hn : 5 ≤ n)
    (α : zOneStarSubsemigroup hn) (x : Chain (n - 2)) :
    ((zOneStarMulEquiv hn α).1.1.unop x).1 =
      (α.1.1.unop (chainElem (x.1 + 2) (by omega) (by have := x.2.2; omega))).1 - 2 :=
  zOneStarMulEquiv_def hn α x

@[simp, grind =] lemma coe_zOneStarMulEquiv_symm_apply {n : ℕ} (hn : 5 ≤ n)
    (β : leftZeroDivisorSubsemigroup (firstElem (by omega : 1 ≤ n - 2))) (y : Chain n) :
    (((zOneStarMulEquiv hn).symm β).1.1.unop y).1 =
      if hy : y.1 ≤ 2 then 1
      else (β.1.1.unop (chainElem (y.1 - 2) (by omega) (by have := y.2.2; omega))).1 + 2 :=
  coe_rOneStarMulEquiv_symm_apply (by omega : 4 ≤ n) β.1 y

/-- Subtype subset of `zOneStarSubsemigroup hn` for $H \cup K$ ($5 \le n$). -/
def hkSubtypeGenSet {n : ℕ} (hn : 5 ≤ n) : Set (zOneStarSubsemigroup hn) :=
  {α | α.1 ∈ hGenSet n ∪ kGenSet n}

lemma hkSubtypeGenSet_def {n : ℕ} (hn : 5 ≤ n) :
    hkSubtypeGenSet hn = {α | α.1 ∈ hGenSet n ∪ kGenSet n} :=
  Set.ext fun _ ↦ Iff.rfl

@[simp, grind =] lemma mem_hkSubtypeGenSet_iff {n : ℕ} (hn : 5 ≤ n)
    {α : zOneStarSubsemigroup hn} :
    α ∈ hkSubtypeGenSet hn ↔ α.1 ∈ hGenSet n ∪ kGenSet n := Iff.rfl

/-- Under `zOneStarMulEquiv hn`, $H \cup K$ maps onto $D_{n-3}(\mathsf{L}_{1, n-2}) \cup E_{n-2}^+$.
-/
theorem image_zOneStarMulEquiv_hkSubtypeGenSet {n : ℕ} (hn : 5 ≤ n) :
    zOneStarMulEquiv hn '' hkSubtypeGenSet hn =
      leftZeroDivisorFirstGenSet (by omega : 3 ≤ n - 2) := by
  ext β; rw [Set.mem_image, mem_leftZeroDivisorFirstGenSet_iff,
    imageCardLayer_leftZeroDivisorSet_first_pred (by omega : 2 ≤ n - 2), Set.mem_union,
    Set.mem_ofPred_eq, mem_ePlusSet_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨α, hα, rfl⟩
    rcases (mem_hkSubtypeGenSet_iff hn).mp hα with ⟨i, hi3, hin, hμ⟩ | ⟨i, hi3, hin, hρ⟩
    · left; refine ⟨i - 2, by omega, by omega, orderPreservingChain_ext fun x ↦ Subtype.ext ?_⟩
      rw [coe_zOneStarMulEquiv_apply, hμ, coe_muTrans_apply, coe_gammaTrans_apply, coe_chainElem]
      have := x.2.1; split_ifs <;> omega
    · right; refine ⟨i - 1, by omega, by omega, orderPreservingChain_ext fun x ↦ Subtype.ext ?_⟩
      rw [coe_zOneStarMulEquiv_apply, hρ, coe_rhoTrans_apply, coe_xiTrans_apply, coe_chainElem]
      have := x.2.1; have := x.2.2; split_ifs <;> omega
  rintro (⟨k, hk1, hkn, hγ⟩ | ⟨k, hk2, hkn, hξ⟩)
  · have hh : muTrans (k + 2) (by omega) (by omega) ∈ hGenSet n := ⟨k + 2, by omega, by omega, rfl⟩
    refine ⟨⟨_, hGenSet_subset_zOneStarSubsemigroup hn hh⟩, Or.inl hh,
      Subtype.ext (orderPreservingChain_ext fun x ↦ Subtype.ext (by
        rw [coe_zOneStarMulEquiv_apply, hγ, coe_gammaTrans_apply, coe_muTrans_apply, coe_chainElem]
        have := x.2.1; split_ifs <;> omega))⟩
  · have hk : rhoTrans (k + 1) (by omega) (by omega) ∈ kGenSet n := ⟨k + 1, by omega, by omega, rfl⟩
    refine ⟨⟨_, kGenSet_subset_zOneStarSubsemigroup hn hk⟩, Or.inr hk,
      Subtype.ext (orderPreservingChain_ext fun x ↦ Subtype.ext (by
        rw [coe_zOneStarMulEquiv_apply, hξ, coe_xiTrans_apply, coe_rhoTrans_apply, coe_chainElem]
        have := x.2.1; have := x.2.2; split_ifs <;> omega))⟩

/-- Corollary 12 (`\label{c12}`): for $5 \le n$, $H \cup K$ is a minimal generating set of
$\mathsf{Z}_1^*$. -/
theorem isMinimalGeneratingSet_hkSubtypeGenSet {n : ℕ} (hn : 5 ≤ n) :
    IsMinimalGeneratingSet (hkSubtypeGenSet hn) := by
  rw [← MulEquiv.isMinimalGeneratingSet_image_iff (zOneStarMulEquiv hn),
    image_zOneStarMulEquiv_hkSubtypeGenSet hn]
  exact isMinimalGeneratingSet_leftZeroDivisorFirstGenSet (by omega : 3 ≤ n - 2)

/-- Rank of $\mathsf{Z}_1^*$: $\mathrm{rank}(\mathsf{Z}_1^*) = 2n - 7$ for $5 \le n$. -/
theorem semigroupRank_zOneStarSubsemigroup {n : ℕ} (hn : 5 ≤ n) :
    semigroupRank (zOneStarSubsemigroup hn) = 2 * n - 7 := by
  rw [MulEquiv.semigroupRank_eq (zOneStarMulEquiv hn),
    semigroupRank_leftZeroDivisorSubsemigroup_first (by omega : 3 ≤ n - 2)]; omega

/-- Ambient subsemigroup generation of $\mathsf{Z}_1^*$ by $H \cup K$ for $5 \le n$. -/
theorem zOneStarSubsemigroup_subset_closure_hk {n : ℕ} (hn : 5 ≤ n) :
    (zOneStarSubsemigroup hn : Set (OrderPreservingChain n)) ⊆
      Subsemigroup.closure (hGenSet n ∪ kGenSet n) :=
  (isGeneratingSet_subtype_iff_subset_closure (zOneStarSubsemigroup hn)
    (Set.union_subset (hGenSet_subset_zOneStarSubsemigroup hn)
      (kGenSet_subset_zOneStarSubsemigroup hn))).mp (isMinimalGeneratingSet_hkSubtypeGenSet hn).1

/-! ### 4. Generating Set $H \cup K \cup M$ of $\mathsf{Z}_1$ — Lemma 13 -/

/-- Subtype subset of `twoSidedZeroDivisorSubsemigroupFirst` for $H \cup K \cup M$ ($5 \le n$). -/
def hkmSubtypeGenSet {n : ℕ} (hn : 5 ≤ n) :
    Set (twoSidedZeroDivisorSubsemigroupFirst (by omega : 2 ≤ n)) :=
  {α | α.1 ∈ hGenSet n ∪ kGenSet n ∪ mGenSet n}

lemma hkmSubtypeGenSet_def {n : ℕ} (hn : 5 ≤ n) :
    hkmSubtypeGenSet hn = {α | α.1 ∈ hGenSet n ∪ kGenSet n ∪ mGenSet n} := Set.ext fun _ ↦ Iff.rfl

@[simp, grind =] lemma mem_hkmSubtypeGenSet_iff {n : ℕ} (hn : 5 ≤ n)
    {α : twoSidedZeroDivisorSubsemigroupFirst (by omega : 2 ≤ n)} :
    α ∈ hkmSubtypeGenSet hn ↔ α.1 ∈ hGenSet n ∪ kGenSet n ∪ mGenSet n := Iff.rfl

private def chainValSum {n : ℕ} (α : OrderPreservingChain n) : ℕ :=
  ∑ x : Chain n, (α.1.unop x).1

private lemma chainValSum_le_sq {n : ℕ} (α : OrderPreservingChain n) : chainValSum α ≤ n * n :=
  (Finset.sum_le_sum fun x _ ↦ (α.1.unop x).2.2).trans_eq
    (by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, card_chain])

private lemma chainValSum_eq_sum_Icc {n : ℕ} (α : OrderPreservingChain n) :
    chainValSum α = ∑ k ∈ Finset.Icc 1 n, evalChainNat α k :=
  Finset.sum_bij (fun (x : Chain n) _ ↦ x.1) (fun x _ ↦ Finset.mem_Icc.mpr ⟨x.2.1, x.2.2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h) (fun k hk ↦ ⟨⟨k, Finset.mem_Icc.mp hk⟩, Finset.mem_univ _, rfl⟩)
    (fun x _ ↦ (evalChainNat_coe α x).symm)

private lemma mem_closure_hkm_of_apply_thirdElem_eq_two {n : ℕ} (hn : 5 ≤ n)
    {α : OrderPreservingChain n}
    (hα : α ∈ twoSidedZeroDivisorSet (firstElem (by omega : 1 ≤ n)))
    (h3 : (α.1.unop (thirdElem (by omega : 3 ≤ n))).1 = 2) :
    α ∈ Subsemigroup.closure (hGenSet n ∪ kGenSet n ∪ mGenSet n) := by
  obtain ⟨h1, h2, hnot_n⟩ := (mem_twoSidedZeroDivisorSet_first_iff (by omega : 2 ≤ n)).mp hα
  have hlt_n : ∀ x : Chain n, (α.1.unop x).1 ≤ n - 1 := fun x ↦ by
    have := (α.1.unop x).2.2; have : (α.1.unop x).1 ≠ n := fun h ↦ hnot_n ⟨x, Subtype.ext h⟩; omega
  by_cases hex_j : ∃ j : Chain n, j ≠ lastElem (by omega : 1 ≤ n) ∧ j ∉ imSet α
  · obtain ⟨j, hj_nen, hj_not⟩ := hex_j
    have hj_ne1 : j.1 ≠ 1 := fun h ↦ hj_not ⟨firstElem (by omega), h1.trans (Subtype.ext h.symm)⟩
    have hj_ne2 : j.1 ≠ 2 := fun h ↦ hj_not ⟨thirdElem (by omega), Subtype.ext (h3.trans h.symm)⟩
    have hj3 : 3 ≤ j.1 := by have := j.2.1; omega
    have hjn : j.1 ≤ n := j.2.2
    have hjn1 : j.1 ≤ n - 1 := by have : j.1 ≠ n := fun h ↦ hj_nen (Subtype.ext h); omega
    let β : OrderPreservingChain n := mkChainTrans
      (fun k ↦ if 2 ≤ evalChainNat α k ∧ evalChainNat α k ≤ j.1 - 1 then
        evalChainNat α k + 1 else evalChainNat α k)
      (fun k hk1 hkn ↦ by
        have hbk := evalChainNat_bounds α hk1 hkn
        have hlt : evalChainNat α k ≤ n - 1 := by rw [evalChainNat_eq α hk1 hkn]; exact hlt_n _
        split_ifs <;> omega)
      (fun u v hu1 hvn huv ↦ by have := evalChainNat_mono α hu1 hvn huv; split_ifs <;> omega)
    have hβ_star : β ∈ zOneStarSubsemigroup hn := (mem_zOneStarSubsemigroup_iff_apply hn).mpr
      ⟨Subtype.ext (by
          have hev1 := (evalChainNat_eq α (by omega) (by omega)).trans (congrArg Subtype.val h1)
          simp only [β, coe_mkChainTrans_apply, coe_firstElem, hev1]; split_ifs <;> omega),
        Subtype.ext (by
          have hev2 := (evalChainNat_eq α (by omega) (by omega)).trans (congrArg Subtype.val h2)
          simp only [β, coe_mkChainTrans_apply, coe_secondElem, coe_firstElem, hev2]
          split_ifs <;> omega),
        by
          rintro ⟨x, hx⟩; have hval := congrArg Subtype.val hx
          simp only [β, coe_mkChainTrans_apply, coe_lastElem] at hval
          have hlt : evalChainNat α x.1 ≤ n - 1 := by rw [evalChainNat_coe]; exact hlt_n x
          split_ifs at hval <;> omega,
        by
          have hev3 := (evalChainNat_eq α (by omega) (by omega)).trans h3
          simp only [β, coe_mkChainTrans_apply, coe_thirdElem, hev3]; split_ifs <;> omega⟩
    have hprod : β * tauTrans j.1 hj3 hjn1 = α :=
      orderPreservingChain_ext fun x ↦ Subtype.ext (by
        simp only [mul_apply_chain, coe_tauTrans_apply, β, coe_mkChainTrans_apply, evalChainNat_coe]
        have hne_j : (α.1.unop x).1 ≠ j.1 := fun h ↦ hj_not ⟨x, Subtype.ext h⟩
        have hle_n1 := hlt_n x; have := (α.1.unop x).2.1; split_ifs <;> omega)
    exact hprod ▸ mul_mem
      (Subsemigroup.closure_mono Set.subset_union_left
        (zOneStarSubsemigroup_subset_closure_hk hn hβ_star))
      (Subsemigroup.subset_closure (Or.inr ⟨j.1, hj3, hjn1, rfl⟩))
  · push Not at hex_j
    have him_eq : imSet α = Set.univ \ {lastElem (by omega : 1 ≤ n)} := by
      ext y; simp only [Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_singleton_iff]
      exact ⟨fun hy heq ↦ hnot_n (heq ▸ hy), hex_j y⟩
    have ha_mem_layer : α ∈
        imageCardLayer (leftZeroDivisorSet (firstElem (by omega : 1 ≤ n))) (n - 1) :=
      ⟨hα.1, by rw [him_eq, ncard_univ_sdiff_singleton]⟩
    rw [imageCardLayer_leftZeroDivisorSet_first_pred (by omega : 2 ≤ n)] at ha_mem_layer
    obtain ⟨k, hk1, hkn, hak⟩ := ha_mem_layer
    have hk_eq1 : k = 1 := by
      by_contra hkne1
      have hval := congrArg (fun γ : OrderPreservingChain n ↦
        (γ.1.unop (secondElem (by omega : 2 ≤ n))).1) hak
      rw [coe_gammaTrans_apply, coe_secondElem, h2, coe_firstElem] at hval
      split_ifs at hval <;> omega
    subst hk_eq1
    rw [hak, ← tauTrans_pred_eq_gammaTrans_one (by omega)]
    exact Subsemigroup.subset_closure (Or.inr ⟨n - 1, by omega, le_rfl, rfl⟩)

/-- Ambient closure formulation of Lemma 13: $\langle H \cup K \cup M \rangle = \mathsf{Z}_1$ for
$5 \le n$. -/
theorem closure_hGenSet_union_kGenSet_union_mGenSet {n : ℕ} (hn : 5 ≤ n) :
    Subsemigroup.closure (hGenSet n ∪ kGenSet n ∪ mGenSet n) =
      twoSidedZeroDivisorSubsemigroupFirst (by omega : 2 ≤ n) := by
  refine le_antisymm (Subsemigroup.closure_le.mpr fun α h ↦
    (mem_zOne_iff (by omega)).mpr
      (h.elim (fun hhk ↦ hhk.elim (hGenSet_subset_twoSidedZeroDivisorSet_first (by omega) ·)
        (kGenSet_subset_twoSidedZeroDivisorSet_first (by omega) ·))
        (mGenSet_subset_twoSidedZeroDivisorSet_first (by omega) ·))) ?_
  have hstep : ∀ (α : OrderPreservingChain n),
      α ∈ twoSidedZeroDivisorSet (firstElem (by omega : 1 ≤ n)) →
      2 ≤ (α.1.unop (thirdElem (by omega : 3 ≤ n))).1 →
      α ∈ Subsemigroup.closure (hGenSet n ∪ kGenSet n ∪ mGenSet n) := fun α hα hge2 ↦ by
    rcases (by omega : 3 ≤ (α.1.unop (thirdElem (by omega : 3 ≤ n))).1 ∨
        (α.1.unop (thirdElem (by omega : 3 ≤ n))).1 = 2) with hge3 | heq2
    · exact Subsemigroup.closure_mono Set.subset_union_left
        (zOneStarSubsemigroup_subset_closure_hk hn ⟨hα, hge3⟩)
    · exact mem_closure_hkm_of_apply_thirdElem_eq_two hn hα heq2
  have hmain : ∀ (d : ℕ) (α : OrderPreservingChain n),
      α ∈ twoSidedZeroDivisorSet (firstElem (by omega : 1 ≤ n)) →
      n * n - chainValSum α ≤ d →
      α ∈ Subsemigroup.closure (hGenSet n ∪ kGenSet n ∪ mGenSet n) := by
    intro d; induction d with
    | zero =>
      intro α hα hd
      have h3_ge1 := (α.1.unop (thirdElem (by omega : 3 ≤ n))).2.1
      rcases (by omega : 2 ≤ (α.1.unop (thirdElem (by omega : 3 ≤ n))).1 ∨
          (α.1.unop (thirdElem (by omega : 3 ≤ n))).1 = 1) with hge2 | heq1
      · exact hstep α hα hge2
      · exfalso
        have hsum_lt : chainValSum α < n * n := by
          calc chainValSum α < ∑ _y : Chain n, n := Finset.sum_lt_sum
                (fun y _ ↦ (α.1.unop y).2.2)
                ⟨thirdElem (by omega : 3 ≤ n), Finset.mem_univ _, by omega⟩
            _ = n * n := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, card_chain]
        omega
    | succ d ih =>
      intro α hα hd
      have h3_ge1 := (α.1.unop (thirdElem (by omega : 3 ≤ n))).2.1
      rcases (by omega : 2 ≤ (α.1.unop (thirdElem (by omega : 3 ≤ n))).1 ∨
          (α.1.unop (thirdElem (by omega : 3 ≤ n))).1 = 1) with hge2 | heq1
      · exact hstep α hα hge2
      · obtain ⟨h1, h2, hnot_n⟩ :=
          (mem_twoSidedZeroDivisorSet_first_iff (by omega : 2 ≤ n)).mp hα
        by_cases hlast1 : (α.1.unop (lastElem (by omega : 1 ≤ n))).1 = 1
        · have hconst : α = constTrans (firstElem (by omega : 1 ≤ n)) :=
            eq_constTrans_iff.mpr fun x ↦ le_antisymm
              ((Subtype.ext hlast1 : α.1.unop (lastElem (by omega)) = firstElem (by omega)) ▸
                α.2 (le_lastElem (by omega) x)) (firstElem_le (by omega) _)
          let t : OrderPreservingChain n := tauTrans (n - 1) (by omega) le_rfl
          have ht_mem : t ∈ Subsemigroup.closure (hGenSet n ∪ kGenSet n ∪ mGenSet n) :=
            Subsemigroup.subset_closure (Or.inr ⟨n - 1, by omega, le_rfl, rfl⟩)
          have hpow_mem : ∀ k, iterMul t k ∈
              Subsemigroup.closure (hGenSet n ∪ kGenSet n ∪ mGenSet n) := by
            intro k; induction k with
            | zero => exact ht_mem
            | succ k ihk => exact mul_mem ihk ht_mem
          have hpow_le : ∀ (k : ℕ) (x : Chain n),
              ((iterMul t k).1.unop x).1 ≤ max 1 (x.1 - (k + 1)) := by
            intro k; induction k with
            | zero =>
              intro x; change ((tauTrans (n - 1) (by omega) le_rfl).1.unop x).1 ≤ _
              rw [coe_tauTrans_apply]; have := x.2.1; have := x.2.2; split_ifs <;> omega
            | succ k ihk =>
              intro x; dsimp only [iterMul]; rw [mul_apply_chain]
              have h1k := ihk x
              have hstep_t : ((tauTrans (n - 1) (by omega) le_rfl).1.unop
                  ((iterMul t k).1.unop x)).1 ≤ max 1 (((iterMul t k).1.unop x).1 - 1) := by
                rw [coe_tauTrans_apply]
                have := ((iterMul t k).1.unop x).2.1; have := ((iterMul t k).1.unop x).2.2
                split_ifs <;> omega
              exact hstep_t.trans (by omega)
          have hpow_const : iterMul t (n - 2) = constTrans (firstElem (by omega : 1 ≤ n)) :=
            eq_constTrans_iff.mpr fun x ↦ Subtype.ext (by
              have hle := hpow_le (n - 2) x; have hge := ((iterMul t (n - 2)).1.unop x).2.1
              have hxn := x.2.2; rw [coe_firstElem]; omega)
          rw [hconst, ← hpow_const]; exact hpow_mem (n - 2)
        · have hlast_gt1 : 1 < (α.1.unop (lastElem (by omega : 1 ≤ n))).1 := by
            have := (α.1.unop (lastElem (by omega : 1 ≤ n))).2.1; omega
          let δ : OrderPreservingChain n := mkChainTrans
            (fun k ↦ if k ≤ 2 then 1 else if k ≤ n - 1 then evalChainNat α (k + 1)
              else evalChainNat α n)
            (fun k hk1 hkn ↦ by
              split_ifs <;> [omega; exact evalChainNat_bounds α (by omega) (by omega);
                exact evalChainNat_bounds α (by omega) le_rfl])
            (fun u v hu1 hvn huv ↦ by
              split_ifs <;> try omega
              · exact (evalChainNat_bounds α (by omega) (by omega)).1
              · exact (evalChainNat_bounds α (by omega) le_rfl).1
              · exact evalChainNat_mono α (by omega) (by omega) (by omega)
              · exact evalChainNat_mono α (by omega) le_rfl (by omega))
          have hδ_mem : δ ∈ twoSidedZeroDivisorSet (firstElem (by omega : 1 ≤ n)) :=
            (mem_twoSidedZeroDivisorSet_first_iff (by omega : 2 ≤ n)).mpr
              ⟨Subtype.ext (by simp [δ]), Subtype.ext (by simp [δ]), by
                rintro ⟨x, hx⟩; have hval := congrArg Subtype.val hx
                simp only [δ, coe_mkChainTrans_apply, coe_lastElem] at hval
                split_ifs at hval
                · omega
                · rw [evalChainNat_eq α (by omega) (by omega)] at hval
                  exact hnot_n ⟨_, Subtype.ext (hval.trans (coe_lastElem _).symm)⟩
                · rw [evalChainNat_eq α (by omega) le_rfl] at hval
                  exact hnot_n ⟨_, Subtype.ext (hval.trans (coe_lastElem _).symm)⟩⟩
          have hprod : tauTrans (n - 1) (by omega) le_rfl * δ = α := by
            rw [tauTrans_pred_eq_gammaTrans_one (by omega)]
            refine orderPreservingChain_ext fun x ↦ Subtype.ext ?_
            rw [mul_apply_chain]; simp only [δ, coe_mkChainTrans_apply, coe_gammaTrans_apply]
            have hx1 := x.2.1; have hxn := x.2.2
            rcases (by omega : x.1 = 1 ∨ x.1 = 2 ∨ x.1 = 3 ∨ (4 ≤ x.1 ∧ x.1 ≤ n)) with
              hx | hx | hx | ⟨hx4, _⟩
            · rw [(Subtype.ext hx : x = firstElem (by omega))]
              simp only [h1, coe_firstElem]; simp
            · rw [(Subtype.ext hx : x = secondElem (by omega))]
              simp only [h2, coe_secondElem, coe_firstElem]; simp
            · rw [(Subtype.ext hx : x = thirdElem (by omega))]
              simp only [heq1, coe_thirdElem]; simp
            · split_ifs <;> try omega
              rw [evalChainNat_eq α (by omega) (by omega)]
              exact congrArg (fun z : Chain n ↦ (α.1.unop z).1)
                (Subtype.ext (by rw [coe_chainElem]; omega))
          have hsum_gt : chainValSum α < chainValSum δ := by
            rw [chainValSum_eq_sum_Icc α, chainValSum_eq_sum_Icc δ]
            have hIcc_ins : ∀ (a b : ℕ), a ≤ b →
                Finset.Icc a b = insert a (Finset.Icc (a + 1) b) := fun a b _ ↦ by
              ext z; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            have htop_n : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
              ext z; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            have hshift : ∑ y ∈ Finset.Icc 3 (n - 1), evalChainNat δ y =
                ∑ z ∈ Finset.Icc 4 n, evalChainNat α z :=
              Finset.sum_bij (fun y _ ↦ y + 1)
                (fun y hy ↦ by rw [Finset.mem_Icc] at hy ⊢; omega) (fun _ _ _ _ h ↦ by omega)
                (fun z hz ↦ ⟨z - 1, by rw [Finset.mem_Icc] at hz ⊢; omega, by
                  rw [Finset.mem_Icc] at hz; omega⟩)
                (fun y hy ↦ by
                  rw [Finset.mem_Icc] at hy
                  rw [evalChainNat_eq δ (by omega) (by omega), coe_mkChainTrans_apply,
                    coe_chainElem]
                  split_ifs <;> omega)
            have hlhs : ∑ y ∈ Finset.Icc 1 n, evalChainNat α y =
                evalChainNat α 1 + (evalChainNat α 2 +
                  (evalChainNat α 3 + ∑ y ∈ Finset.Icc 4 n, evalChainNat α y)) := by
              rw [hIcc_ins 1 n (by omega), Finset.sum_insert (by simp),
                hIcc_ins 2 n (by omega), Finset.sum_insert (by simp),
                hIcc_ins 3 n (by omega), Finset.sum_insert (by simp)]
            rw [hlhs, htop_n, Finset.sum_insert (by simp; omega),
              hIcc_ins 1 (n - 1) (by omega), Finset.sum_insert (by simp),
              hIcc_ins 2 (n - 1) (by omega), Finset.sum_insert (by simp),
              (evalChainNat_eq α (by omega) (by omega)).trans (congrArg Subtype.val h1),
              (evalChainNat_eq α (by omega) (by omega)).trans (congrArg Subtype.val h2),
              (evalChainNat_eq α (by omega) (by omega)).trans heq1, coe_firstElem, hshift]
            have hδ12 : evalChainNat δ 1 = 1 ∧ evalChainNat δ 2 = 1 :=
              ⟨by rw [evalChainNat_eq δ (by omega) (by omega), coe_mkChainTrans_apply,
                    coe_chainElem]; simp,
               by rw [evalChainNat_eq δ (by omega) (by omega), coe_mkChainTrans_apply,
                    coe_chainElem]; simp⟩
            have hδn : evalChainNat δ n = (α.1.unop (lastElem (by omega : 1 ≤ n))).1 := by
              rw [evalChainNat_eq δ (by omega) le_rfl, coe_mkChainTrans_apply, coe_chainElem,
                evalChainNat_eq α (by omega) le_rfl,
                (Subtype.ext (by rw [coe_chainElem, coe_lastElem]) :
                  chainElem n (by omega) le_rfl = lastElem (by omega : 1 ≤ n))]
              split_ifs <;> omega
            omega
          have := chainValSum_le_sq δ
          exact hprod ▸ mul_mem
            (Subsemigroup.subset_closure (Or.inr ⟨n - 1, by omega, le_rfl, rfl⟩))
            (ih δ hδ_mem (by omega))
  exact fun α hα ↦ hmain (n * n - chainValSum α) α hα le_rfl

/-- Lemma 13 (`\label{l13}`): for $5 \le n$, $H \cup K \cup M$ is a generating set of
$\mathsf{Z}_1$. -/
theorem isGeneratingSet_hkmSubtypeGenSet {n : ℕ} (hn : 5 ≤ n) :
    IsGeneratingSet (hkmSubtypeGenSet hn) := by
  refine (isGeneratingSet_subtype_iff_subset_closure
    (twoSidedZeroDivisorSubsemigroupFirst (by omega : 2 ≤ n))
    (B := hGenSet n ∪ kGenSet n ∪ mGenSet n)
    (fun _ h ↦ h.elim (fun hhk ↦ hhk.elim (hGenSet_subset_twoSidedZeroDivisorSet_first (by omega) ·)
      (kGenSet_subset_twoSidedZeroDivisorSet_first (by omega) ·))
      (mGenSet_subset_twoSidedZeroDivisorSet_first (by omega) ·))).mpr ?_
  rw [closure_hGenSet_union_kGenSet_union_mGenSet hn]

/-! ### 5. Minimal Generating Set $H \cup M \cup \{\rho\}$, Rank $2n - 5$, and $\rho$ — Theorem 14
-/

/-- The witness transformation $\rho \in D_{n-3}(\mathsf{Z}_1)$ ($5 \le n$) sending
$1, 2 \mapsto 1$, $x \mapsto x + 1$ for $3 \le x \le n - 2$, and $n - 1, n \mapsto n - 1$. -/
@[expose] def rhoWitnessTrans {n : ℕ} (hn : 5 ≤ n) : OrderPreservingChain n :=
  mkChainTrans (fun x ↦ if x ≤ 2 then 1 else if x ≤ n - 2 then x + 1 else n - 1)
    (fun x hx1 hxn ↦ by split_ifs <;> omega) (fun x y hx1 _ hxy ↦ by split_ifs <;> omega)

lemma rhoWitnessTrans_def {n : ℕ} (hn : 5 ≤ n) (x : Chain n) :
    ((rhoWitnessTrans hn).1.unop x).1 =
      if x.1 ≤ 2 then 1 else if x.1 ≤ n - 2 then x.1 + 1 else n - 1 := rfl

@[simp, grind =] lemma coe_rhoWitnessTrans_apply {n : ℕ} (hn : 5 ≤ n) (x : Chain n) :
    ((rhoWitnessTrans hn).1.unop x).1 =
      if x.1 ≤ 2 then 1 else if x.1 ≤ n - 2 then x.1 + 1 else n - 1 := rfl

/-- For $5 \le n$, `rhoWitnessTrans hn` belongs to $\mathsf{Z}_1$. -/
theorem rhoWitnessTrans_mem_twoSidedZeroDivisorSet_first {n : ℕ} (hn : 5 ≤ n) :
    rhoWitnessTrans hn ∈ twoSidedZeroDivisorSet (firstElem (by omega : 1 ≤ n)) := by
  rw [mem_twoSidedZeroDivisorSet_first_iff (by omega : 2 ≤ n)]
  refine ⟨Subtype.ext (by simp), Subtype.ext (by simp), fun ⟨x, hx⟩ ↦ ?_⟩
  have hval := congrArg Subtype.val hx
  rw [coe_rhoWitnessTrans_apply, coe_lastElem] at hval; split_ifs at hval <;> omega

/-- For $5 \le n$, `rhoWitnessTrans hn` is not order-decreasing since $3\rho = 4 > 3$. -/
theorem not_isOrderDecreasing_rhoWitnessTrans {n : ℕ} (hn : 5 ≤ n) :
    ¬ IsOrderDecreasing (rhoWitnessTrans hn) := by
  rw [isOrderDecreasing_iff]; push Not
  refine ⟨thirdElem (by omega : 3 ≤ n), ?_⟩
  change 3 < ((rhoWitnessTrans hn).1.unop (thirdElem (by omega : 3 ≤ n))).1
  rw [coe_rhoWitnessTrans_apply, coe_thirdElem]; split_ifs <;> omega

/-- Key factorization $\mu_i \rho \tau_i = \rho_i$ for $3 \le i \le n - 2$ and $5 \le n$. -/
theorem muTrans_mul_rhoWitnessTrans_mul_tauTrans {n : ℕ} (hn : 5 ≤ n) (i : ℕ) (hi3 : 3 ≤ i)
    (hin : i ≤ n - 2) :
    muTrans i hi3 (by omega) * rhoWitnessTrans hn * tauTrans i hi3 (by omega) =
      rhoTrans i hi3 hin := by
  refine orderPreservingChain_ext fun x ↦ Subtype.ext ?_
  rw [mul_apply_chain, mul_apply_chain, coe_tauTrans_apply, coe_rhoWitnessTrans_apply,
    coe_muTrans_apply, coe_rhoTrans_apply]
  have := x.2.1; have := x.2.2; repeat' split_ifs <;> omega

/-- Subtype subset of `twoSidedZeroDivisorSubsemigroupFirst` for $H \cup M \cup \{\rho\}$
($5 \le n$). -/
def hmRhoSubtypeGenSet {n : ℕ} (hn : 5 ≤ n) :
    Set (twoSidedZeroDivisorSubsemigroupFirst (by omega : 2 ≤ n)) :=
  {α | α.1 ∈ hGenSet n ∪ mGenSet n ∪ {rhoWitnessTrans hn}}

lemma hmRhoSubtypeGenSet_def {n : ℕ} (hn : 5 ≤ n) :
    hmRhoSubtypeGenSet hn = {α | α.1 ∈ hGenSet n ∪ mGenSet n ∪ {rhoWitnessTrans hn}} :=
  Set.ext fun _ ↦ Iff.rfl

@[simp, grind =] lemma mem_hmRhoSubtypeGenSet_iff {n : ℕ} (hn : 5 ≤ n)
    {α : twoSidedZeroDivisorSubsemigroupFirst (by omega : 2 ≤ n)} :
    α ∈ hmRhoSubtypeGenSet hn ↔ α.1 ∈ hGenSet n ∪ mGenSet n ∪ {rhoWitnessTrans hn} := Iff.rfl

/-- Cardinality of `hmRhoSubtypeGenSet hn`: $\lvert H \cup M \cup \{\rho\} \rvert = 2n - 5$ for
$5 \le n$. -/
theorem ncard_hmRhoSubtypeGenSet {n : ℕ} (hn : 5 ≤ n) :
    (hmRhoSubtypeGenSet hn).ncard = 2 * n - 5 := by
  have himg : Subtype.val '' hmRhoSubtypeGenSet hn =
      hGenSet n ∪ mGenSet n ∪ {rhoWitnessTrans hn} := Set.ext fun α ↦ ⟨fun ⟨_, hx, h⟩ ↦ h ▸ hx,
    fun h ↦ ⟨⟨α, (mem_zOne_iff (by omega)).mpr
      (h.elim (fun hhm ↦ hhm.elim (hGenSet_subset_twoSidedZeroDivisorSet_first (by omega) ·)
        (mGenSet_subset_twoSidedZeroDivisorSet_first (by omega) ·))
        (fun hρ ↦ hρ ▸ rhoWitnessTrans_mem_twoSidedZeroDivisorSet_first hn))⟩, h, rfl⟩⟩
  have hnot_mem : rhoWitnessTrans hn ∉ hGenSet n ∪ mGenSet n := by
    rintro (⟨i, hi3, hin, h⟩ | ⟨i, hi3, hin, h⟩)
    · have hval := congrArg (fun α : OrderPreservingChain n ↦
        (α.1.unop (thirdElem (by omega : 3 ≤ n))).1) h
      rw [coe_rhoWitnessTrans_apply, coe_muTrans_apply, coe_thirdElem] at hval
      split_ifs at hval <;> omega
    · have hval := congrArg (fun α : OrderPreservingChain n ↦
        (α.1.unop (thirdElem (by omega : 3 ≤ n))).1) h
      rw [coe_rhoWitnessTrans_apply, coe_tauTrans_apply, coe_thirdElem] at hval
      split_ifs at hval <;> omega
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective, himg,
    Set.ncard_union_eq (Set.disjoint_singleton_right.mpr hnot_mem)
      (Set.toFinite _) (Set.toFinite _),
    Set.ncard_union_eq (disjoint_hGenSet_mGenSet n) (Set.toFinite _) (Set.toFinite _),
    ncard_hGenSet, ncard_mGenSet, Set.ncard_singleton]; omega

/-- For $5 \le n$, $H \cup M \cup \{\rho\}$ is a generating set of $\mathsf{Z}_1$. -/
theorem isGeneratingSet_hmRhoSubtypeGenSet {n : ℕ} (hn : 5 ≤ n) :
    IsGeneratingSet (hmRhoSubtypeGenSet hn) := by
  let B : Set (OrderPreservingChain n) := hGenSet n ∪ mGenSet n ∪ {rhoWitnessTrans hn}
  refine (isGeneratingSet_subtype_iff_subset_closure
    (twoSidedZeroDivisorSubsemigroupFirst (by omega : 2 ≤ n)) (B := B)
    (fun _ h ↦ h.elim (fun hhm ↦ hhm.elim (hGenSet_subset_twoSidedZeroDivisorSet_first (by omega) ·)
      (mGenSet_subset_twoSidedZeroDivisorSet_first (by omega) ·))
      (fun hρ ↦ hρ ▸ rhoWitnessTrans_mem_twoSidedZeroDivisorSet_first hn))).mpr ?_
  rw [← closure_hGenSet_union_kGenSet_union_mGenSet hn]
  refine (Subsemigroup.closure_mono ?_).trans (le_of_eq (Subsemigroup.closure_eq _))
  rintro α ((hh | ⟨i, hi3, hin, rfl⟩) | hm)
  · exact Subsemigroup.subset_closure (Or.inl (Or.inl hh))
  · rw [← muTrans_mul_rhoWitnessTrans_mul_tauTrans hn i hi3 hin]
    exact mul_mem (mul_mem (Subsemigroup.subset_closure (Or.inl (Or.inl ⟨i, hi3, by omega, rfl⟩)))
      (Subsemigroup.subset_closure (Or.inr rfl)))
      (Subsemigroup.subset_closure (Or.inl (Or.inr ⟨i, hi3, by omega, rfl⟩)))
  · exact Subsemigroup.subset_closure (Or.inl (Or.inr hm))

/-- Every element $\tau_i \in M$ ($3 \le i \le n - 1$) is undecomposable in $\mathsf{Z}_1$ for
$5 \le n$. -/
theorem isUndecomposable_tauTrans_subtype {n : ℕ} (hn : 5 ≤ n) (i : ℕ) (hi3 : 3 ≤ i)
    (hin : i ≤ n - 1) :
    IsUndecomposable (⟨tauTrans i hi3 hin,
      (mem_twoSidedZeroDivisorSubsemigroupFirst_iff (by omega)).mpr
        (mem_twoSidedZeroDivisorSet_iff.mp
          (tauTrans_mem_twoSidedZeroDivisorSet_first i hi3 hin))⟩ :
      twoSidedZeroDivisorSubsemigroupFirst (by omega : 2 ≤ n)) := by
  rw [isUndecomposable_iff]; intro a b hab
  have hmul : tauTrans i hi3 hin = a.1 * b.1 := congrArg Subtype.val hab
  obtain ⟨ha1, ha2, han⟩ := (mem_twoSidedZeroDivisorSet_first_iff (by omega : 2 ≤ n)).mp a.2
  obtain ⟨hb1, hb2, hbn⟩ := (mem_twoSidedZeroDivisorSet_first_iff (by omega : 2 ≤ n)).mp b.2
  have ha_lt_n : ∀ x : Chain n, (a.1.1.unop x).1 ≤ n - 1 := fun x ↦ by
    have := (a.1.1.unop x).2.2; have : (a.1.1.unop x).1 ≠ n := fun h ↦ han ⟨x, Subtype.ext h⟩
    omega
  have hb_lt_n : ∀ x : Chain n, (b.1.1.unop x).1 ≤ n - 1 := fun x ↦ by
    have := (b.1.1.unop x).2.2; have : (b.1.1.unop x).1 ≠ n := fun h ↦ hbn ⟨x, Subtype.ext h⟩
    omega
  have h3a_ge3 : 3 ≤ (a.1.1.unop (thirdElem (by omega : 3 ≤ n))).1 := by
    by_contra! hlt
    have hev := congrArg (fun γ : OrderPreservingChain n ↦
      (γ.1.unop (thirdElem (by omega : 3 ≤ n))).1) hmul
    rw [mul_apply_chain, coe_tauTrans_apply, coe_thirdElem] at hev
    have hba1 : (b.1.1.unop (a.1.1.unop (thirdElem (by omega : 3 ≤ n)))).1 = 1 := by
      have := (a.1.1.unop (thirdElem (by omega : 3 ≤ n))).2.1
      rcases (by omega : (a.1.1.unop (thirdElem (by omega : 3 ≤ n))).1 = 1 ∨
          (a.1.1.unop (thirdElem (by omega : 3 ≤ n))).1 = 2) with h1 | h2
      · rw [(Subtype.ext h1 : a.1.1.unop (thirdElem (by omega)) = firstElem (by omega)), hb1]; rfl
      · rw [(Subtype.ext h2 : a.1.1.unop (thirdElem (by omega)) = secondElem (by omega)), hb2]; rfl
    split_ifs at hev <;> omega
  have ha_step : ∀ (k : ℕ) (hk3 : 3 ≤ k) (hkn : k + 1 ≤ n - 1),
      (a.1.1.unop (chainElem k (by omega) (by omega))).1 <
        (a.1.1.unop (chainElem (k + 1) (by omega) (by omega))).1 := by
    intro k hk3 hkn
    have hmono : (a.1.1.unop (chainElem k (by omega) (by omega))).1 ≤
        (a.1.1.unop (chainElem (k + 1) (by omega) (by omega))).1 :=
      a.1.2 (by change k ≤ k + 1; omega)
    have hne : (a.1.1.unop (chainElem k (by omega) (by omega))).1 ≠
        (a.1.1.unop (chainElem (k + 1) (by omega) (by omega))).1 := fun huv ↦ by
      have hev_u := congrArg (fun γ : OrderPreservingChain n ↦
        (γ.1.unop (chainElem k (by omega) (by omega))).1) hmul
      have hev_v := congrArg (fun γ : OrderPreservingChain n ↦
        (γ.1.unop (chainElem (k + 1) (by omega) (by omega))).1) hmul
      rw [mul_apply_chain, coe_tauTrans_apply, coe_chainElem] at hev_u hev_v
      rw [congrArg Subtype.val
        (congrArg (fun z : Chain n ↦ b.1.1.unop z) (Subtype.ext huv))] at hev_u
      repeat' split_ifs at hev_u hev_v <;> omega
    omega
  have ha_low : ∀ (k : ℕ) (hk3 : 3 ≤ k) (hkn : k ≤ n - 1),
      k ≤ (a.1.1.unop (chainElem k (by omega) (by omega))).1 := by
    intro k; induction k with
    | zero => intro hk3; omega
    | succ m ih =>
      intro hm3 hmn; rcases eq_or_lt_of_le hm3 with hm_eq | hm_gt
      · have hm2 : m = 2 := by omega
        subst hm2; exact h3a_ge3
      · have := ih (by omega) (by omega); have := ha_step m (by omega) hmn; omega
  have ha_high : ∀ (d k : ℕ) (hk3 : 3 ≤ k) (hkn : k ≤ n - 1), k + d = n - 1 →
      (a.1.1.unop (chainElem k (by omega) (by omega))).1 ≤ k := by
    intro d; induction d with
    | zero => intro k hk3 hkn hkd; have hkeq : k = n - 1 := by omega
              subst hkeq; exact ha_lt_n _
    | succ d ih =>
      intro k hk3 hkn hkd
      have := ih (k + 1) (by omega) (by omega) (by omega); have := ha_step k hk3 (by omega); omega
  have ha_fix : ∀ (k : ℕ) (hk3 : 3 ≤ k) (hkn : k ≤ n - 1),
      a.1.1.unop (chainElem k (by omega) (by omega)) = chainElem k (by omega) (by omega) := by
    intro k hk3 hkn; refine Subtype.ext ?_
    have hlo := ha_low k hk3 hkn; have hhi := ha_high (n - 1 - k) k hk3 hkn (by omega)
    rw [coe_chainElem]; omega
  right; refine Subtype.ext (orderPreservingChain_ext fun x ↦ Subtype.ext ?_)
  have hx1 := x.2.1; have hxn := x.2.2
  rcases (by omega : x.1 = 1 ∨ x.1 = 2 ∨ (3 ≤ x.1 ∧ x.1 ≤ n - 1) ∨ x.1 = n) with
    hx | hx | ⟨hx3, hxn1⟩ | hx
  · rw [(Subtype.ext hx : x = firstElem (by omega))]
    simp only [hb1, coe_tauTrans_apply, coe_firstElem]; simp
  · rw [(Subtype.ext hx : x = secondElem (by omega))]
    simp only [hb2, coe_tauTrans_apply, coe_secondElem, coe_firstElem]; simp
  · have hev := congrArg (fun γ : OrderPreservingChain n ↦
      (γ.1.unop (chainElem x.1 (by omega) (by omega))).1) hmul
    rw [mul_apply_chain, ha_fix x.1 hx3 hxn1] at hev
    rw [(Subtype.ext rfl : chainElem x.1 (by omega) (by omega : x.1 ≤ n) = x)] at hev
    exact hev.symm
  · rw [(Subtype.ext hx : x = lastElem (by omega : 1 ≤ n))]
    have hev_n := congrArg (fun γ : OrderPreservingChain n ↦
      (γ.1.unop (lastElem (by omega : 1 ≤ n))).1) hmul
    rw [mul_apply_chain] at hev_n
    have hmono : (b.1.1.unop (a.1.1.unop (lastElem (by omega : 1 ≤ n)))).1 ≤
        (b.1.1.unop (lastElem (by omega : 1 ≤ n))).1 := b.1.2 (le_lastElem (by omega) _)
    have hlast_le := hb_lt_n (lastElem (by omega : 1 ≤ n))
    simp only [coe_tauTrans_apply, coe_lastElem] at hev_n ⊢; split_ifs at hev_n ⊢ <;> omega

private lemma muTrans_apply_eq_iff_of_lt {n : ℕ} {i : ℕ} (hi3 : 3 ≤ i) (hin : i ≤ n - 1)
    {u v : Chain n} (huv : u < v) :
    (muTrans i hi3 hin).1.unop u = (muTrans i hi3 hin).1.unop v ↔
      (u.1 = 1 ∧ v.1 = 2) ∨ (u.1 = i ∧ v.1 = i + 1) := by
  change u.1 < v.1 at huv; rw [Subtype.ext_iff, coe_muTrans_apply, coe_muTrans_apply]
  have hu1 := u.2.1; have hv1 := v.2.1; split_ifs <;> omega

/-- Lower bound for Theorem 14: every generating set of $\mathsf{Z}_1$ ($5 \le n$) has
cardinality at least $2n - 5$. -/
theorem le_ncard_of_isGeneratingSet_twoSidedZeroDivisorFirst {n : ℕ} (hn : 5 ≤ n)
    {A : Set (twoSidedZeroDivisorSubsemigroupFirst (by omega : 2 ≤ n))}
    (hA : IsGeneratingSet A) : 2 * n - 5 ≤ A.ncard := by
  classical
  let S := twoSidedZeroDivisorSubsemigroupFirst (by omega : 2 ≤ n)
  let Msub : Set S := {α | α.1 ∈ mGenSet n}
  have hM_sub_A : Msub ⊆ A := by
    rintro ⟨_, _⟩ ⟨j, hj3, hjn, rfl⟩
    exact (isUndecomposable_tauTrans_subtype hn j hj3 hjn).mem_of_isGeneratingSet hA
  have hM_card : Msub.ncard = n - 3 := by
    have himg : Subtype.val '' Msub = mGenSet n := Set.ext fun α ↦ ⟨fun ⟨_, hx, h⟩ ↦ h ▸ hx,
      fun h ↦ ⟨⟨α, (mem_zOne_iff (by omega)).mpr
        (mGenSet_subset_twoSidedZeroDivisorSet_first (by omega) h)⟩, h, rfl⟩⟩
    rw [← Set.ncard_image_of_injective _ Subtype.val_injective, himg, ncard_mGenSet]
  have hex : ∀ i : Set.Icc 3 (n - 1), ∃ b ∈ A \ Msub,
      (∀ u v : Chain n, b.1.1.unop u = b.1.1.unop v →
        (muTrans i.1 i.2.1 i.2.2).1.unop u = (muTrans i.1 i.2.1 i.2.2).1.unop v) ∧
      b.1.1.unop (chainElem i.1 (by have := i.2.1; omega) (by have := i.2.2; omega)) =
        b.1.1.unop (chainElem (i.1 + 1) (by omega) (by have := i.2.2; omega)) ∧
      IsOrderDecreasing b.1 := by
    rintro ⟨i, hi3, hin⟩
    let mi : S := ⟨muTrans i hi3 hin, (mem_zOne_iff (by omega)).mpr
      (muTrans_mem_twoSidedZeroDivisorSet_first i hi3 hin)⟩
    obtain ⟨a, l, ha, _, hfold⟩ :=
      mem_closure_iff_exists_list.mp (isGeneratingSet_iff_forall_mem.mp hA mi)
    have hfac : a = mi ∨ ∃ c : S, a * c = mi := by
      cases l with
      | nil => exact Or.inl hfold
      | cons d l' => exact Or.inr ⟨l'.foldl (· * ·) d,
          by rw [List.foldl_cons, list_foldl_mul_assoc] at hfold; exact hfold⟩
    have hker : ∀ u v : Chain n, a.1.1.unop u = a.1.1.unop v →
        (muTrans i hi3 hin).1.unop u = (muTrans i hi3 hin).1.unop v := fun u v huv ↦ by
      rcases hfac with rfl | ⟨c, h_eq⟩
      · exact huv
      · rw [show muTrans i hi3 hin = a.1 * c.1 from congrArg Subtype.val h_eq.symm,
          mul_apply_chain, mul_apply_chain, huv]
    obtain ⟨ha1, ha2, han⟩ := (mem_twoSidedZeroDivisorSet_first_iff (by omega : 2 ≤ n)).mp a.2
    have ha_lt_n : ∀ x : Chain n, (a.1.1.unop x).1 ≤ n - 1 := fun x ↦ by
      have := (a.1.1.unop x).2.2
      have : (a.1.1.unop x).1 ≠ n := fun h ↦ han ⟨x, Subtype.ext h⟩; omega
    have h3a_ge3 : 3 ≤ (a.1.1.unop (thirdElem (by omega : 3 ≤ n))).1 := by
      by_contra! hlt
      rcases hfac with rfl | ⟨c, h_eq⟩
      · dsimp only [mi] at hlt
        rw [coe_muTrans_apply, coe_thirdElem] at hlt; split_ifs at hlt <;> omega
      · obtain ⟨hc1, hc2, _⟩ := (mem_twoSidedZeroDivisorSet_first_iff (by omega : 2 ≤ n)).mp c.2
        have hev := congrArg (fun γ : S ↦ (γ.1.1.unop (thirdElem (by omega : 3 ≤ n))).1) h_eq
        dsimp only [mi] at hev
        rw [MulMemClass.coe_mul, mul_apply_chain, coe_muTrans_apply, coe_thirdElem] at hev
        have := (a.1.1.unop (thirdElem (by omega : 3 ≤ n))).2.1
        rcases (by omega : (a.1.1.unop (thirdElem (by omega : 3 ≤ n))).1 = 1 ∨
            (a.1.1.unop (thirdElem (by omega : 3 ≤ n))).1 = 2) with h1 | h2
        · rw [(Subtype.ext h1 : a.1.1.unop (thirdElem (by omega)) = firstElem (by omega)),
            hc1, coe_firstElem] at hev; split_ifs at hev <;> omega
        · rw [(Subtype.ext h2 : a.1.1.unop (thirdElem (by omega)) = secondElem (by omega)),
            hc2, coe_firstElem] at hev; split_ifs at hev <;> omega
    have ha_not_M : a ∉ Msub := fun ⟨j, hj3, hjn, haj⟩ ↦ by
      have hval := congrArg (fun α : OrderPreservingChain n ↦
        (α.1.unop (thirdElem (by omega : 3 ≤ n))).1) haj
      rw [coe_tauTrans_apply, coe_thirdElem] at hval; split_ifs at hval <;> omega
    have hcoll : a.1.1.unop (chainElem i (by omega) (by omega)) =
        a.1.1.unop (chainElem (i + 1) (by omega) (by omega)) := by
      by_contra hne_coll
      have hinj : Set.InjOn a.1.1.unop (Set.univ \ {firstElem (by omega : 1 ≤ n)}) := by
        intro u hu v hv huv; rcases lt_trichotomy u v with hlt | rfl | hgt
        · rcases (muTrans_apply_eq_iff_of_lt hi3 hin hlt).mp (hker u v huv) with
            ⟨hu1, _⟩ | ⟨hui, hvi⟩
          · exact False.elim (hu.2 (Subtype.ext hu1))
          · exact False.elim (hne_coll ((Subtype.ext hui : u = chainElem i (by omega) (by omega)) ▸
              (Subtype.ext hvi : v = chainElem (i + 1) (by omega) (by omega)) ▸ huv))
        · rfl
        · rcases (muTrans_apply_eq_iff_of_lt hi3 hin hgt).mp (hker v u huv.symm) with
            ⟨hv1, _⟩ | ⟨hvi, hui⟩
          · exact False.elim (hv.2 (Subtype.ext hv1))
          · exact False.elim (hne_coll ((Subtype.ext hvi : v = chainElem i (by omega) (by omega)) ▸
              (Subtype.ext hui : u = chainElem (i + 1) (by omega) (by omega)) ▸ huv.symm))
      have him_eq : imSet a.1 = Set.univ \ {lastElem (by omega : 1 ≤ n)} := by
        refine Set.eq_of_subset_of_ncard_le
          (fun y hy ↦ ⟨Set.mem_univ y, fun hyn ↦ han ((Set.mem_singleton_iff.mp hyn) ▸ hy)⟩) ?_
          (Set.toFinite _)
        have hle := Set.ncard_le_ncard
          (Set.image_subset_range a.1.1.unop (Set.univ \ {firstElem (by omega : 1 ≤ n)}))
          (Set.toFinite _)
        rw [hinj.ncard_image, ncard_univ_sdiff_singleton] at hle
        rwa [ncard_univ_sdiff_singleton (lastElem (by omega : 1 ≤ n))]
      have ha_mem_layer : a.1 ∈
          imageCardLayer (leftZeroDivisorSet (firstElem (by omega : 1 ≤ n))) (n - 1) :=
        ⟨a.2.1, by rw [him_eq, ncard_univ_sdiff_singleton]⟩
      rw [imageCardLayer_leftZeroDivisorSet_first_pred (by omega : 2 ≤ n)] at ha_mem_layer
      obtain ⟨k, hk1, hkn, hak⟩ := ha_mem_layer
      have hk_eq1 : k = 1 := by
        by_contra hkne1
        have hval := congrArg (fun α : OrderPreservingChain n ↦
          (α.1.unop (secondElem (by omega : 2 ≤ n))).1) hak
        rw [coe_gammaTrans_apply, coe_secondElem, ha2, coe_firstElem] at hval
        split_ifs at hval <;> omega
      subst hk_eq1
      have hval3 := congrArg (fun α : OrderPreservingChain n ↦
        (α.1.unop (thirdElem (by omega : 3 ≤ n))).1) hak
      rw [coe_gammaTrans_apply, coe_thirdElem] at hval3; split_ifs at hval3 <;> omega
    have hdec : IsOrderDecreasing a.1 := by
      have hstep_lt : ∀ (k : ℕ) (hk3 : 3 ≤ k) (hkn : k + 1 ≤ n), k ≠ i →
          (a.1.1.unop (chainElem k (by omega) (by omega))).1 <
            (a.1.1.unop (chainElem (k + 1) (by omega) hkn)).1 := by
        intro k hk3 hkn hki
        have hmono : (a.1.1.unop (chainElem k (by omega) (by omega))).1 ≤
            (a.1.1.unop (chainElem (k + 1) (by omega) hkn)).1 := a.1.2 (by change k ≤ k + 1; omega)
        have hne : (a.1.1.unop (chainElem k (by omega) (by omega))).1 ≠
            (a.1.1.unop (chainElem (k + 1) (by omega) hkn)).1 := fun h ↦ by
          rcases (muTrans_apply_eq_iff_of_lt hi3 hin (by change k < k + 1; omega)).mp
            (hker _ _ (Subtype.ext h)) with ⟨h1, _⟩ | ⟨heq, _⟩ <;>
            [simp only [coe_chainElem] at h1; simp only [coe_chainElem] at heq] <;> omega
        omega
      have hhigh : ∀ (d k : ℕ) (hk : i + 1 ≤ k) (hkn : k ≤ n), k + d = n →
          (a.1.1.unop (chainElem k (by omega) hkn)).1 ≤ k - 1 := by
        intro d; induction d with
        | zero => intro k hk hkn hkd; have hkeq : k = n := by omega
                  subst hkeq; exact ha_lt_n _
        | succ d ih =>
          intro k hk hkn hkd
          have := ih (k + 1) (by omega) (by omega) (by omega)
          have := hstep_lt k (by omega) (by omega) (by omega); omega
      have hmid : ∀ (d k : ℕ) (hk3 : 3 ≤ k) (hki : k ≤ i), k + d = i →
          (a.1.1.unop (chainElem k (by omega) (by omega))).1 ≤ k := by
        intro d; induction d with
        | zero =>
          intro k hk3 hki hkd; have hkeq : k = i := by omega
          have hhi := hhigh (n - (i + 1)) (i + 1) le_rfl (by omega) (by omega)
          rw [← congrArg Subtype.val hcoll] at hhi
          have hxeq : chainElem k (by omega) (by omega : k ≤ n) =
              chainElem i (by omega) (by omega : i ≤ n) := Subtype.ext (by simp [hkeq])
          rw [hxeq]; omega
        | succ d ih =>
          intro k hk3 hki hkd
          have := ih (k + 1) (by omega) (by omega) (by omega)
          have := hstep_lt k hk3 (by omega) (by omega); omega
      rw [isOrderDecreasing_iff]; intro x; change (a.1.1.unop x).1 ≤ x.1
      have hx1 := x.2.1; have hxn := x.2.2
      by_cases hx2 : x.1 ≤ 2
      · rcases (by omega : x.1 = 1 ∨ x.1 = 2) with h1 | h2
        · rw [(Subtype.ext h1 : x = firstElem (by omega))]; simp only [ha1, coe_firstElem]; omega
        · rw [(Subtype.ext h2 : x = secondElem (by omega))]
          simp only [ha2, coe_secondElem, coe_firstElem]; omega
      · by_cases hxi : x.1 ≤ i
        · have hm := hmid (i - x.1) x.1 (by omega) hxi (by omega)
          rw [(Subtype.ext rfl : chainElem x.1 (by omega) hxn = x)] at hm; omega
        · have hhi := hhigh (n - x.1) x.1 (by omega) hxn (by omega)
          rw [(Subtype.ext rfl : chainElem x.1 (by omega) hxn = x)] at hhi; omega
    exact ⟨a, ⟨ha, ha_not_M⟩, hker, hcoll, hdec⟩
  let pick : ℕ → S := fun i ↦ if hi : 3 ≤ i ∧ i ≤ n - 1 then Classical.choose (hex ⟨i, hi.1, hi.2⟩)
    else ⟨_, (mem_zOne_iff (by omega)).mpr (rhoWitnessTrans_mem_twoSidedZeroDivisorSet_first hn)⟩
  have hpick_spec : ∀ i (hi3 : 3 ≤ i) (hin : i ≤ n - 1), pick i ∈ A \ Msub ∧
      (∀ u v, (pick i).1.1.unop u = (pick i).1.1.unop v →
        (muTrans i hi3 hin).1.unop u = (muTrans i hi3 hin).1.unop v) ∧
      (pick i).1.1.unop (chainElem i (by omega) (by omega)) =
        (pick i).1.1.unop (chainElem (i + 1) (by omega) (by omega)) ∧
      IsOrderDecreasing (pick i).1 := fun i hi3 hin ↦ by
    simp only [pick, hi3, hin, and_self, ↓reduceDIte]
    exact Classical.choose_spec (hex ⟨i, hi3, hin⟩)
  have hpick_inj : Set.InjOn pick (Finset.Icc 3 (n - 1) : Set ℕ) := by
    intro i hi j hj hij; rw [Finset.mem_coe, Finset.mem_Icc] at hi hj
    have hci := (hpick_spec i hi.1 hi.2).2.2.1; rw [hij] at hci
    have hlt : chainElem i (by omega) (by omega : i ≤ n) <
        chainElem (i + 1) (by omega) (by omega) := by simp only [chainElem_lt_chainElem]; omega
    rcases (muTrans_apply_eq_iff_of_lt hj.1 hj.2 hlt).mp ((hpick_spec j hj.1 hj.2).2.1 _ _ hci) with
      ⟨h1, _⟩ | ⟨heq, _⟩ <;> [simp only [coe_chainElem] at h1; simpa only [coe_chainElem] using heq]
    omega
  let P : Set S := pick '' (Finset.Icc 3 (n - 1) : Set ℕ)
  have hP_sub : P ⊆ A \ Msub := by
    rintro _ ⟨i, hi, rfl⟩; rw [Finset.mem_coe, Finset.mem_Icc] at hi
    exact (hpick_spec i hi.1 hi.2).1
  have hB_card : (Msub ∪ P).ncard = 2 * n - 6 := by
    rw [Set.ncard_union_eq (Set.disjoint_left.mpr fun _ hxM hxP ↦ (hP_sub hxP).2 hxM)
        (Set.toFinite _) (Set.toFinite _), hM_card,
      ncard_image_finset_Icc (by omega : 3 ≤ n - 1) pick hpick_inj]; omega
  have hne_B : A ≠ Msub ∪ P := fun hAB ↦ by
    obtain ⟨a, l, ha, hl, hfold⟩ := mem_closure_iff_exists_list.mp
      (isGeneratingSet_iff_forall_mem.mp hA ⟨rhoWitnessTrans hn,
        (mem_zOne_iff (by omega)).mpr (rhoWitnessTrans_mem_twoSidedZeroDivisorSet_first hn)⟩)
    have hmem_cl : rhoWitnessTrans hn ∈ Subsemigroup.closure (Subtype.val '' A) :=
      mem_closure_iff_exists_list.mpr ⟨a.1, l.map Subtype.val, ⟨a, ha, rfl⟩, fun y hy ↦ by
        obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy; exact ⟨z, hl z hz, rfl⟩,
        (foldl_val_map S a l).trans (congrArg Subtype.val hfold)⟩
    refine not_isOrderDecreasing_rhoWitnessTrans hn (isOrderDecreasing_of_mem_closure ?_ hmem_cl)
    rintro _ ⟨x, hx, rfl⟩
    rcases hAB ▸ hx with ⟨j, hj3, hjn, hxj⟩ | ⟨i, hi, rfl⟩
    · rw [hxj]; exact isOrderDecreasing_tauTrans j hj3 hjn
    · rw [Finset.mem_coe, Finset.mem_Icc] at hi; exact (hpick_spec i hi.1 hi.2).2.2.2
  have hlt := Set.ncard_lt_ncard
    (ssubset_of_subset_of_ne (Set.union_subset hM_sub_A (hP_sub.trans Set.sdiff_subset)) hne_B.symm)
    (Set.toFinite A)
  omega

/-- For $5 \le n$, $H \cup M \cup \{\rho\}$ is a minimal generating set of $\mathsf{Z}_1$. -/
theorem isMinimalGeneratingSet_hmRhoSubtypeGenSet {n : ℕ} (hn : 5 ≤ n) :
    IsMinimalGeneratingSet (hmRhoSubtypeGenSet hn) :=
  isMinimalGeneratingSet_of_isGeneratingSet_of_forall_le (isGeneratingSet_hmRhoSubtypeGenSet hn)
    fun _ hA ↦ (ncard_hmRhoSubtypeGenSet hn).symm ▸
      le_ncard_of_isGeneratingSet_twoSidedZeroDivisorFirst hn hA

/-- Theorem 14 (`\label{t14}`): for $5 \le n$, the rank of $\mathsf{Z}_1$ equals $2n - 5$. -/
theorem semigroupRank_twoSidedZeroDivisorSubsemigroupFirst {n : ℕ} (hn : 5 ≤ n) :
    semigroupRank (twoSidedZeroDivisorSubsemigroupFirst (by omega : 2 ≤ n)) = 2 * n - 5 :=
  (isMinimalGeneratingSet_hmRhoSubtypeGenSet hn).2.symm.trans (ncard_hmRhoSubtypeGenSet hn)

/-- Theorem 14 (`\label{t14}`): for $5 \le n$, the rank of $\mathsf{Z}_n$ equals $2n - 5$. -/
theorem semigroupRank_twoSidedZeroDivisorSubsemigroupLast {n : ℕ} (hn : 5 ≤ n) :
    semigroupRank (twoSidedZeroDivisorSubsemigroupLast (by omega : 2 ≤ n)) = 2 * n - 5 :=
  (semigroupRank_twoSidedZeroDivisorSubsemigroupFirst_eq_last (by omega : 2 ≤ n)).symm.trans
    (semigroupRank_twoSidedZeroDivisorSubsemigroupFirst hn)

/-- Boundary sharpness at $n = 5$: $\rho = (1, 1, 4, 4, 4)$ is undecomposable in $\mathsf{Z}_1$. -/
theorem isUndecomposable_rhoWitnessTrans_five :
    IsUndecomposable (⟨rhoWitnessTrans (by decide : 5 ≤ 5),
      (mem_twoSidedZeroDivisorSubsemigroupFirst_iff (by decide : 2 ≤ 5)).mpr
        (mem_twoSidedZeroDivisorSet_iff.mp
          (rhoWitnessTrans_mem_twoSidedZeroDivisorSet_first (by decide : 5 ≤ 5)))⟩ :
      twoSidedZeroDivisorSubsemigroupFirst (by decide : 2 ≤ 5)) := by
  rw [isUndecomposable_iff]; intro a b hab
  have hmul : rhoWitnessTrans (by decide : 5 ≤ 5) = a.1 * b.1 := congrArg Subtype.val hab
  obtain ⟨hb1, hb2, _⟩ := (mem_twoSidedZeroDivisorSet_first_iff (by decide : 2 ≤ 5)).mp b.2
  have hle4 : ∀ (u : twoSidedZeroDivisorSubsemigroupFirst (by decide : 2 ≤ 5)) (x : Chain 5),
      (u.1.1.unop x).1 ≤ 4 := fun u x ↦ by
    obtain ⟨_, _, hun⟩ := (mem_twoSidedZeroDivisorSet_first_iff (by decide : 2 ≤ 5)).mp u.2
    have := (u.1.1.unop x).2.2; have : (u.1.1.unop x).1 ≠ 5 := fun h ↦ hun ⟨x, Subtype.ext h⟩; omega
  have heq_rho : ∀ (u : twoSidedZeroDivisorSubsemigroupFirst (by decide : 2 ≤ 5)),
      (u.1.1.unop (thirdElem (by decide : 3 ≤ 5))).1 = 4 →
      u.1 = rhoWitnessTrans (by decide : 5 ≤ 5) := fun u hu3 ↦ by
    obtain ⟨hu1, hu2, _⟩ := (mem_twoSidedZeroDivisorSet_first_iff (by decide : 2 ≤ 5)).mp u.2
    refine orderPreservingChain_ext fun x ↦ Subtype.ext (by
      rw [coe_rhoWitnessTrans_apply]; have := x.2.1; have := x.2.2
      rcases (by omega : x.1 = 1 ∨ x.1 = 2 ∨ x.1 = 3 ∨ (4 ≤ x.1 ∧ x.1 ≤ 5)) with hx | hx | hx | _
      · rw [(Subtype.ext hx : x = firstElem (by decide)), hu1, coe_firstElem]; simp
      · rw [(Subtype.ext hx : x = secondElem (by decide)), hu2, coe_firstElem]; simp
      · rw [(Subtype.ext hx : x = thirdElem (by decide))]; simp [hu3]
      · have : 4 ≤ (u.1.1.unop x).1 := hu3 ▸ u.1.2 (by change 3 ≤ x.1; omega)
        have := hle4 u x; split_ifs <;> omega)
  let x3 : Chain 5 := thirdElem (by decide : 3 ≤ 5)
  have hev3 := congrArg (fun γ : OrderPreservingChain 5 ↦ (γ.1.unop x3).1) hmul
  rw [mul_apply_chain, coe_rhoWitnessTrans_apply, coe_thirdElem] at hev3
  simp only [show ¬ (3 : ℕ) ≤ 2 by decide, show (3 : ℕ) ≤ 5 - 2 by decide, ↓reduceIte] at hev3
  have := hle4 a x3; have := (a.1.1.unop x3).2.1
  rcases (by omega : (a.1.1.unop x3).1 = 1 ∨ (a.1.1.unop x3).1 = 2 ∨
      (a.1.1.unop x3).1 = 3 ∨ (a.1.1.unop x3).1 = 4) with hy | hy | hy | hy
  · rw [(Subtype.ext hy : a.1.1.unop x3 = firstElem (by decide)), hb1, coe_firstElem] at hev3
    omega
  · rw [(Subtype.ext hy : a.1.1.unop x3 = secondElem (by decide)), hb2, coe_firstElem] at hev3
    omega
  · dsimp only [x3] at hev3
    rw [(Subtype.ext hy : a.1.1.unop (thirdElem (by decide : 3 ≤ 5)) =
      thirdElem (by decide : 3 ≤ 5))] at hev3
    exact Or.inr (Subtype.ext (heq_rho b (by omega)))
  · exact Or.inl (Subtype.ext (heq_rho a hy))

/-- Post-Theorem-14 remark (TeX lines 510–519): for $6 \le n$, `rhoWitnessTrans hn` factors as
$\rho = \alpha \beta$ with $\alpha, \beta \in D_{n-3}(\mathsf{Z}_1) \setminus \{\rho\}$, so
$\rho$ is not undecomposable in $\mathsf{Z}_1$. -/
theorem not_isUndecomposable_rhoWitnessTrans {n : ℕ} (hn : 6 ≤ n) :
    ¬ IsUndecomposable (⟨rhoWitnessTrans (by omega : 5 ≤ n),
      (mem_twoSidedZeroDivisorSubsemigroupFirst_iff (by omega : 2 ≤ n)).mpr
        (mem_twoSidedZeroDivisorSet_iff.mp
          (rhoWitnessTrans_mem_twoSidedZeroDivisorSet_first (by omega : 5 ≤ n)))⟩ :
      twoSidedZeroDivisorSubsemigroupFirst (by omega : 2 ≤ n)) := by
  let α : OrderPreservingChain n := mkChainTrans
    (fun x ↦ if x ≤ 2 then 1 else if x = 3 then 3 else if x ≤ n - 2 then x + 1 else n - 1)
    (fun x hx1 hxn ↦ by split_ifs <;> omega) (fun x y hx1 _ hxy ↦ by split_ifs <;> omega)
  let aSub : twoSidedZeroDivisorSubsemigroupFirst (by omega : 2 ≤ n) :=
    ⟨α, (mem_zOne_iff (by omega)).mpr ((mem_twoSidedZeroDivisorSet_first_iff (by omega : 2 ≤ n)).mpr
      ⟨Subtype.ext (by simp [α]), Subtype.ext (by simp [α]), fun ⟨x, hx⟩ ↦ by
        have hval := congrArg Subtype.val hx
        simp only [α, coe_mkChainTrans_apply, coe_lastElem] at hval; split_ifs at hval <;> omega⟩)⟩
  let bSub : twoSidedZeroDivisorSubsemigroupFirst (by omega : 2 ≤ n) :=
    ⟨rhoTrans 3 le_rfl (by omega), (mem_zOne_iff (by omega)).mpr
      (rhoTrans_mem_twoSidedZeroDivisorSet_first 3 le_rfl (by omega))⟩
  rw [isUndecomposable_iff]; push Not
  refine ⟨aSub, bSub, Subtype.ext (orderPreservingChain_ext fun x ↦ Subtype.ext ?_),
    fun ha ↦ ?_, fun hb ↦ ?_⟩
  · rw [MulMemClass.coe_mul, mul_apply_chain]; dsimp only [aSub, bSub, α]
    rw [coe_rhoTrans_apply, coe_mkChainTrans_apply, coe_rhoWitnessTrans_apply]
    have := x.2.1; have := x.2.2; repeat' split_ifs <;> omega
  · have hval := congrArg (fun u : twoSidedZeroDivisorSubsemigroupFirst (by omega : 2 ≤ n) ↦
      (u.1.1.unop (thirdElem (by omega : 3 ≤ n))).1) ha
    dsimp only [aSub, α] at hval
    rw [coe_mkChainTrans_apply, coe_rhoWitnessTrans_apply, coe_thirdElem] at hval
    split_ifs at hval <;> omega
  · have hval := congrArg (fun u : twoSidedZeroDivisorSubsemigroupFirst (by omega : 2 ≤ n) ↦
      (u.1.1.unop (chainElem 4 (by omega) (by omega))).1) hb
    dsimp only [bSub] at hval
    rw [coe_rhoTrans_apply, coe_rhoWitnessTrans_apply, coe_chainElem] at hval
    split_ifs at hval <;> omega

end Papers.arxiv_2507_04900
