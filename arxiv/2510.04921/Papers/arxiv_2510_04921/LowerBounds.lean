module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard Cleve, Zhiqian Ding, Luke
   Schaeffer, "Improved Clifford operations in constant commutative depth", arXiv:2510.04921,
   https://arxiv.org/abs/2510.04921. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_04921.LowerBoundsLinear
public import Papers.arxiv_2510_04921.LowerBoundsCommute
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Commutative-Depth and Depth–Size Counting Lower Bounds for Clifford Circuits

This module formalizes the Clifford lower bounds of Section 4.3 of Cleve–Ding–Schaeffer
(`arXiv:2510.04921`):
- `thm_lower_bound_clifford` (`thm:lower_bound_clifford`): on sufficiently many qubits (all
  `n ≥ 29`), there exist Clifford operations requiring commutative depth at least `4` over
  `generalizedCliffordGateSet` (and hence `cliffordGateSet`).
- `thm_lower_bound_clifford_with_swap`: the same depth-`≥ 4` lower bound with two-qubit `SWAP`
  gates added (`n ≥ 128`), matching the proof text of `thm:lower_bound_clifford`.
- `thm_clifford_depth_size_tradeoff` and `cor_clifford_const_depth_size` (final unlabeled theorem
  of Section 4.3): for every `n : ℕ`, there exists an `n`-qubit Clifford unitary requiring either
  commutative depth `d ≥ n / 5` or at least `n^2 / (2 * (1 + log₂ d))` two-qubit gates; in
  particular, `O(1)` commutative depth requires `Ω(n^2)` gates.
-/

public section

namespace Papers.arxiv_2510_04921

open Matrix Finset Cslib.Quantum Cslib.BitString

/-! ### Part 4: Theorem (`thm:lower_bound_clifford`), with SWAPs, and Depth–Size Tradeoff -/

/-- Pick a canonical Clifford representative for each of the `24` elements of `CliffordQuot 1`. -/
private noncomputable def rep1q (c : CliffordQuot 1) : Gate 1 :=
  (Quotient.out c).1

private theorem rep1q_isClifford (c : CliffordQuot 1) : IsCliffordUnitary (rep1q c) :=
  (Quotient.out c).2

private theorem upToPhase_rep1q {U : Gate 1} (hU : IsCliffordUnitary U) :
    UpToPhase U (rep1q (toCliffordQuot U hU)) := by
  have h : toCliffordQuot (rep1q (toCliffordQuot U hU)) (rep1q_isClifford _) =
      toCliffordQuot U hU :=
    toCliffordQuot_out (toCliffordQuot U hU)
  exact ((toCliffordQuot_eq_iff _ _).mp h).symm

/-- Every `d`-layer (`d ≥ 1`) circuit over `generalizedCliffordGateSet` with `twoQubitSize ≤ s`
(or unrestricted size when `d * C(n, 2) ≤ s`) lands in the image of a finite code space of size
`24^(n*d) * 3^n * ∑_{k=0}^s C(d * C(n, 2), k)`. -/
private theorem card_clifford_image_depth_size_le (n d s : ℕ) (hd : 1 ≤ d) :
    ∃ T : Finset (CliffordQuot n),
      T.card ≤ 24 ^ (n * d) * 3 ^ n *
        (∑ k ∈ Finset.range (s + 1), Nat.choose (d * (n * (n - 1) / 2)) k) ∧
      ∀ C : LayeredCircuit generalizedCliffordGateSet n,
        C.depth = d → (C.twoQubitSize ≤ s ∨ d * (n * (n - 1) / 2) ≤ s) →
        ∀ (U : unitaryGroup (Fin n → Bool) ℂ) (hU : IsCliffordUnitary U),
          UpToPhase C.matrix U → toCliffordQuot U hU ∈ T := by
  classical
  let _ : Fintype (CliffordQuot 1) := cliffordQuotFintype 1
  let Edge := {p : Fin n × Fin n // p.1 < p.2}
  let Site := Fin d × Edge
  have hcard_edge : Fintype.card Edge = n * (n - 1) / 2 := by
    have htri : Fintype.card Edge =
        (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2).card := by
      rw [Fintype.card_subtype]
    rw [htri]
    have h2 : 2 * (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2).card =
        n * (n - 1) := by
      let Slt := Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2
      let Sgt := Finset.univ.filter fun p : Fin n × Fin n => p.2 < p.1
      let Seq := Finset.univ.filter fun p : Fin n × Fin n => p.1 = p.2
      have hcard_gt : Sgt.card = Slt.card := by
        refine Finset.card_bij (fun p _ => (p.2, p.1)) (fun p hp => ?_) (fun p₁ _ p₂ _ h => ?_)
          (fun p hp => ?_)
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩
        · exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
        · exact ⟨(p.2, p.1),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩, rfl⟩
      have hcard_eq : Seq.card = n := by
        have hseq : Seq.card = (Finset.univ : Finset (Fin n)).card :=
          Finset.card_bij (fun p _ => p.1) (fun _ _ => Finset.mem_univ _)
            (fun p₁ hp₁ p₂ hp₂ h => Prod.ext h (by
              have h1 := (Finset.mem_filter.mp hp₁).2
              have h2 := (Finset.mem_filter.mp hp₂).2
              rw [← h1, ← h2, h]))
            (fun i _ => ⟨(i, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
        simpa using hseq
      have hunion : Slt ∪ Sgt ∪ Seq = Finset.univ := by
        ext ⟨i, j⟩; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          Slt, Sgt, Seq, iff_true]
        rcases lt_trichotomy i j with h | h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inr h
        · exact Or.inl (Or.inr h)
      have hd1 : Disjoint Slt Sgt := Finset.disjoint_left.mpr fun p h1 h2 =>
        lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      have hd2 : Disjoint (Slt ∪ Sgt) Seq := Finset.disjoint_left.mpr fun p h1 h2 => by
        have heq := (Finset.mem_filter.mp h2).2
        rcases Finset.mem_union.mp h1 with h | h
        · exact ne_of_lt (Finset.mem_filter.mp h).2 heq
        · exact ne_of_gt (Finset.mem_filter.mp h).2 heq
      have htot := congrArg Finset.card hunion
      rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, hcard_gt, hcard_eq,
        Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at htot
      change 2 * Slt.card = n * (n - 1)
      cases n with
      | zero => simp [Slt]
      | succ m =>
        simp only [Nat.add_sub_cancel]
        have : (m + 1) * (m + 1) = (m + 1) * m + (m + 1) := by ring
        omega
    omega
  have hcard_site : Fintype.card Site = d * (n * (n - 1) / 2) := by
    rw [Fintype.card_prod, Fintype.card_fin, hcard_edge]
  let SmallSets : Finset (Finset Site) := Finset.univ.filter fun A : Finset Site => A.card ≤ s
  have hcard_small : SmallSets.card ≤
      ∑ k ∈ Finset.range (s + 1), Nat.choose (d * (n * (n - 1) / 2)) k := by
    have hsub : SmallSets ⊆ (Finset.range (s + 1)).biUnion fun k =>
        Finset.powersetCard k (Finset.univ : Finset Site) := by
      intro A hA
      have hle := (Finset.mem_filter.mp hA).2
      refine Finset.mem_biUnion.mpr ⟨A.card, Finset.mem_range.mpr (by omega), ?_⟩
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩
    calc SmallSets.card
        ≤ ((Finset.range (s + 1)).biUnion fun k =>
            Finset.powersetCard k (Finset.univ : Finset Site)).card := Finset.card_le_card hsub
      _ ≤ ∑ k ∈ Finset.range (s + 1),
            (Finset.powersetCard k (Finset.univ : Finset Site)).card := Finset.card_biUnion_le
      _ = ∑ k ∈ Finset.range (s + 1), Nat.choose (d * (n * (n - 1) / 2)) k := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.card_powersetCard, Finset.card_univ, hcard_site]
  let Code :=
    (Fin d → Fin n → CliffordQuot 1) × (Fin n → PauliAxis) × {A : Finset Site // A ∈ SmallSets}
  let decodeU : Code → unitaryGroup (Fin n → Bool) ℂ := fun ⟨Sc, ax, ⟨A, _⟩⟩ =>
    (singleQubitLayer fun q => (axisToZ (ax q))⁻¹).matrix *
      (List.ofFn fun r : Fin d =>
        czEdgeMat (Finset.univ.filter fun e : Edge => (r, e) ∈ A) *
          (singleQubitLayer fun q => rep1q (Sc r q)).matrix).reverse.prod
  have hdecode_cl : ∀ c : Code, IsCliffordUnitary (decodeU c) := by
    rintro ⟨Sc, ax, ⟨A, _⟩⟩
    refine (isCliffordUnitary_singleQubitLayer _ fun q =>
      isCliffordUnitary_of_mem_singleQubitCliffordGroup
        (inv_mem (axisToZ_mem_singleQubitCliffordGroup _))).mul ?_
    have hprod_cl : ∀ L : List (unitaryGroup (Fin n → Bool) ℂ),
        (∀ U ∈ L, IsCliffordUnitary U) → IsCliffordUnitary L.prod := by
      intro L hL; induction L with
      | nil => exact IsCliffordUnitary.one n
      | cons U Us ih =>
        exact (hL U List.mem_cons_self).mul (ih fun V h => hL V (List.mem_cons_of_mem U h))
    apply hprod_cl
    intro U hU
    rw [List.mem_reverse, List.mem_ofFn] at hU
    rcases hU with ⟨r, rfl⟩
    exact (isCliffordUnitary_czEdgeMat _).mul
      (isCliffordUnitary_singleQubitLayer _ fun q => rep1q_isClifford _)
  let decode : Code → CliffordQuot n := fun c => toCliffordQuot (decodeU c) (hdecode_cl c)
  refine ⟨Finset.univ.image decode, ?_, ?_⟩
  · calc (Finset.univ.image decode).card
        ≤ (Finset.univ : Finset Code).card := Finset.card_image_le
      _ = Fintype.card Code := Finset.card_univ
      _ = 24 ^ (n * d) * 3 ^ n * SmallSets.card := by
          have hcard_axis : Fintype.card PauliAxis = 3 := by
            let e : PauliAxis ≃ Fin 3 :=
              { toFun := fun p => match p with | .X => 0 | .Y => 1 | .Z => 2
                invFun := fun i => match i with | ⟨0, _⟩ => .X | ⟨1, _⟩ => .Y | ⟨2, _⟩ => .Z
                left_inv := fun p => by cases p <;> rfl
                right_inv := fun i => by fin_cases i <;> rfl }
            rw [Fintype.card_congr e, Fintype.card_fin]
          rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
            Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, card_cliffordQuot_one,
            hcard_axis, Fintype.card_coe, ← pow_mul, mul_assoc]
      _ ≤ 24 ^ (n * d) * 3 ^ n *
            (∑ k ∈ Finset.range (s + 1), Nat.choose (d * (n * (n - 1) / 2)) k) :=
          Nat.mul_le_mul_left _ hcard_small
  · intro C hCd hCs U hU hCU
    subst hCd
    rcases generalizedCliffordCircuit_telescope C hd with ⟨S, finalAxis, E, hSmem, hEsum, hCmat⟩
    let Sc : Fin C.depth → Fin n → CliffordQuot 1 := fun r q =>
      toCliffordQuot (S r q) (isCliffordUnitary_of_mem_singleQubitCliffordGroup (hSmem r q))
    let A : Finset Site := Finset.univ.filter fun p : Site => p.2 ∈ E p.1
    have hA_card : A.card = ∑ r : Fin C.depth, (E r).card := by
      let eA : A ≃ Σ r : Fin C.depth, E r :=
        { toFun := fun ⟨⟨r, e⟩, h⟩ => ⟨r, ⟨e, (Finset.mem_filter.mp h).2⟩⟩
          invFun := fun ⟨r, ⟨e, h⟩⟩ => ⟨(r, e), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
          right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl }
      rw [← Fintype.card_coe, Fintype.card_congr eA, Fintype.card_sigma]
      simp [Fintype.card_coe]
    have hA_mem : A ∈ SmallSets := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rcases hCs with h1 | h2
      · exact hA_card ▸ hEsum.trans h1
      · calc A.card ≤ (Finset.univ : Finset Site).card := Finset.card_le_univ A
          _ = C.depth * (n * (n - 1) / 2) := by rw [Finset.card_univ, hcard_site]
          _ ≤ s := h2
    have hE_eq : ∀ r : Fin C.depth, (Finset.univ.filter fun e : Edge => (r, e) ∈ A) = E r := by
      intro r; ext e; simp [A]
    have hup_prod : ∀ (L₁ L₂ : List (unitaryGroup (Fin n → Bool) ℂ)),
        L₁.length = L₂.length →
        (∀ (k : ℕ) (h1 : k < L₁.length) (h2 : k < L₂.length),
          UpToPhase (L₁[k]'h1) (L₂[k]'h2)) →
        UpToPhase L₁.prod L₂.prod := by
      intro L₁
      induction L₁ with
      | nil =>
        intro L₂ hlen _; cases L₂ with
        | nil => exact UpToPhase.refl 1
        | cons _ _ => simp at hlen
      | cons a as ih =>
        intro L₂ hlen hget; cases L₂ with
        | nil => simp at hlen
        | cons b bs =>
          exact (hget 0 (by simp) (by simp)).mul
            (ih bs (Nat.succ.inj hlen) fun k h1 h2 =>
              hget (k + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2))
    have hC_up : UpToPhase C.matrix (decodeU (Sc, finalAxis, ⟨A, hA_mem⟩)) := by
      rw [hCmat]
      refine (UpToPhase.refl _).mul ?_
      apply hup_prod
      · simp
      · intro k h1 h2
        simp only [List.length_reverse, List.length_ofFn] at h1 h2
        simp only [List.getElem_reverse, List.getElem_ofFn, List.length_ofFn]
        rw [hE_eq]
        exact (UpToPhase.refl _).mul (singleQubitLayer_upToPhase fun q =>
          upToPhase_rep1q (isCliffordUnitary_of_mem_singleQubitCliffordGroup (hSmem _ q)))
    have hdec_eq : decode (Sc, finalAxis, ⟨A, hA_mem⟩) = toCliffordQuot U hU := by
      rw [toCliffordQuot_eq_iff]
      exact hC_up.symm.trans hCU
    exact Finset.mem_image.mpr ⟨(Sc, finalAxis, ⟨A, hA_mem⟩), Finset.mem_univ _, hdec_eq⟩

/-- Explicit threshold version of Theorem (`thm:lower_bound_clifford`): for every `n ≥ 29`, there
exists an `n`-qubit Clifford unitary requiring commutative depth at least `4` over
`generalizedCliffordGateSet` (and hence also over `cliffordGateSet`). -/
theorem thm_lower_bound_clifford_explicit {n : ℕ} (hn : 29 ≤ n) :
    ∃ U : unitaryGroup (Fin n → Bool) ℂ, IsCliffordUnitary U ∧
      ∀ C : LayeredCircuit generalizedCliffordGateSet n,
        UpToPhase C.matrix U → 4 ≤ C.depth := by
  classical
  let _ : Fintype (CliffordQuot n) := cliffordQuotFintype n
  have h1 := card_clifford_image_depth_size_le n 1 (1 * (n * (n - 1) / 2)) (by decide)
  have h2 := card_clifford_image_depth_size_le n 2 (2 * (n * (n - 1) / 2)) (by decide)
  have h3 := card_clifford_image_depth_size_le n 3 (3 * (n * (n - 1) / 2)) (by decide)
  rcases h1 with ⟨T1, hT1c, hT1m⟩
  rcases h2 with ⟨T2, hT2c, hT2m⟩
  rcases h3 with ⟨T3, hT3c, hT3m⟩
  let T0 : Finset (CliffordQuot n) := {toCliffordQuot 1 (IsCliffordUnitary.one n)}
  let Tall : Finset (CliffordQuot n) := T0 ∪ T1 ∪ T2 ∪ T3
  have hsum_full : ∀ M : ℕ, ∑ k ∈ Finset.range (M + 1), Nat.choose M k = 2 ^ M :=
    Nat.sum_range_choose
  rw [hsum_full] at hT1c hT2c hT3c
  have hbound : ∀ d : ℕ, d ≤ 3 →
      24 ^ (n * d) * 3 ^ n * 2 ^ (d * (n * (n - 1) / 2)) ≤
        2 ^ (17 * n + 3 * (n * (n - 1) / 2)) := by
    intro d hd
    have h24 : 24 ^ (n * d) ≤ 2 ^ (15 * n) := by
      calc 24 ^ (n * d) ≤ (2 ^ 5) ^ (n * d) := Nat.pow_le_pow_left (by decide) _
        _ = 2 ^ (5 * (n * d)) := (pow_mul 2 5 _).symm
        _ ≤ 2 ^ (15 * n) := Nat.pow_le_pow_right (by decide) (by nlinarith)
    have h3 : 3 ^ n ≤ 2 ^ (2 * n) := by
      calc 3 ^ n ≤ (2 ^ 2) ^ n := Nat.pow_le_pow_left (by decide) n
        _ = 2 ^ (2 * n) := (pow_mul 2 2 n).symm
    have h2e : 2 ^ (d * (n * (n - 1) / 2)) ≤ 2 ^ (3 * (n * (n - 1) / 2)) :=
      Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hd)
    calc 24 ^ (n * d) * 3 ^ n * 2 ^ (d * (n * (n - 1) / 2))
        ≤ 2 ^ (15 * n) * 2 ^ (2 * n) * 2 ^ (3 * (n * (n - 1) / 2)) :=
          Nat.mul_le_mul (Nat.mul_le_mul h24 h3) h2e
      _ = 2 ^ (17 * n + 3 * (n * (n - 1) / 2)) := by
          rw [← pow_add, ← pow_add]; congr 1; ring
  have hTall_le : Tall.card ≤ 4 * 2 ^ (17 * n + 3 * (n * (n - 1) / 2)) := by
    have h0 : T0.card ≤ 2 ^ (17 * n + 3 * (n * (n - 1) / 2)) := by
      simp [T0, Nat.one_le_pow]
    calc Tall.card
        ≤ T0.card + T1.card + T2.card + T3.card := by
          exact le_trans (Finset.card_union_le _ _)
            (Nat.add_le_add_right (le_trans (Finset.card_union_le _ _)
              (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _)
      _ ≤ _ := by
          have h1' := le_trans hT1c (hbound 1 (by decide))
          have h2' := le_trans hT2c (hbound 2 (by decide))
          have h3' := le_trans hT3c (hbound 3 (by decide))
          omega
  have hlt : Tall.card < (Finset.univ : Finset (CliffordQuot n)).card := by
    rw [Finset.card_univ]
    have hlow := card_cliffordQuot_lower n
    have h8 : 8 * 2 ^ (17 * n + 3 * (n * (n - 1) / 2)) ≤ 2 ^ (2 * n * n + 3 * n) := by
      rw [show (8 : ℕ) = 2 ^ 3 by decide, ← pow_add]
      refine Nat.pow_le_pow_right (by decide) ?_
      have hdiv : 2 * (n * (n - 1) / 2) ≤ n * (n - 1) := Nat.mul_div_le _ 2
      have hnn : n * (n - 1) ≤ n * n := Nat.mul_le_mul_left n (Nat.sub_le n 1)
      have h2nn : 2 * n * n = 2 * (n * n) := by ring
      have hquad : 6 + 28 * n ≤ n * n := by nlinarith
      omega
    omega
  rcases Finset.exists_mem_notMem_of_card_lt_card hlt with ⟨qU, _, hqU_not⟩
  refine ⟨(Quotient.out qU).1, (Quotient.out qU).2, ?_⟩
  intro C hCU
  by_contra hlt4
  push Not at hlt4
  have hmem_all : toCliffordQuot (Quotient.out qU).1 (Quotient.out qU).2 ∈ Tall := by
    have hd_cases : C.depth = 0 ∨ C.depth = 1 ∨ C.depth = 2 ∨ C.depth = 3 := by omega
    rcases hd_cases with hd0 | hd1 | hd2 | hd3
    · have hnil : C.layers = [] :=
        List.eq_nil_of_length_eq_zero ((LayeredCircuit.depth_eq_layers_length C).symm.trans hd0)
      have hC1 : C.matrix = 1 := by simp [LayeredCircuit.matrix_eq_flatten, hnil]
      rw [hC1] at hCU
      have heq : toCliffordQuot (Quotient.out qU).1 (Quotient.out qU).2 =
          toCliffordQuot 1 (IsCliffordUnitary.one n) :=
        (toCliffordQuot_eq_iff _ _).mpr hCU.symm
      rw [heq]; simp [Tall, T0]
    · have hmem := hT1m C hd1 (Or.inr (le_refl _)) _ (Quotient.out qU).2 hCU
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hmem))
    · have hmem := hT2m C hd2 (Or.inr (le_refl _)) _ (Quotient.out qU).2 hCU
      exact Finset.mem_union_left _ (Finset.mem_union_right _ hmem)
    · have hmem := hT3m C hd3 (Or.inr (le_refl _)) _ (Quotient.out qU).2 hCU
      exact Finset.mem_union_right _ hmem
  have hqeq : toCliffordQuot (Quotient.out qU).1 (Quotient.out qU).2 = qU :=
    toCliffordQuot_out qU
  rw [hqeq] at hmem_all
  exact hqU_not hmem_all

/-- **Theorem (`thm:lower_bound_clifford`)**: on sufficiently many qubits, there exist Clifford
operations requiring commutative depth `4` or more (over `generalizedCliffordGateSet`, and in
particular over `cliffordGateSet`). -/
theorem thm_lower_bound_clifford :
    ∃ N : ℕ, ∀ n ≥ N, ∃ U : unitaryGroup (Fin n → Bool) ℂ, IsCliffordUnitary U ∧
      ∀ C : LayeredCircuit generalizedCliffordGateSet n,
        UpToPhase C.matrix U → 4 ≤ C.depth :=
  ⟨29, fun _ hn => thm_lower_bound_clifford_explicit hn⟩

/-- Corollary of `thm_lower_bound_clifford` specialized to the standard `cliffordGateSet`. -/
theorem thm_lower_bound_clifford_standard :
    ∃ N : ℕ, ∀ n ≥ N, ∃ U : unitaryGroup (Fin n → Bool) ℂ, IsCliffordUnitary U ∧
      ∀ C : LayeredCircuit cliffordGateSet n,
        UpToPhase C.matrix U → 4 ≤ C.depth := by
  rcases thm_lower_bound_clifford with ⟨N, hN⟩
  refine ⟨N, fun n hn => ?_⟩
  rcases hN n hn with ⟨U, hU, hlb⟩
  refine ⟨U, hU, fun C hCU => ?_⟩
  have h := hlb (C.mono cliffordGateSet_subset_generalizedCliffordGateSet)
    (by simpa [LayeredCircuit.matrix_mono] using hCU)
  simpa [LayeredCircuit.depth_mono] using h

/-! ### Part 5: SWAP-extended gate set (`thm:lower_bound_clifford` proof text) -/

/-- The two-qubit `SWAP` gate `|a, b⟩ ↦ |b, a⟩` as a `Gate 2`. -/
noncomputable def swapGate : Gate 2 :=
  Gate.ofPerm (Equiv.piCongrLeft' (fun _ : Fin 2 => Bool) (Equiv.swap (0 : Fin 2) 1))

/-- The extended Clifford gate set including generalized CNOTs, single-qubit Cliffords, and
two-qubit `SWAP` gates (as used in the proof of `thm:lower_bound_clifford`). -/
noncomputable def generalizedCliffordSwapGateSet : Set (Σ k, Gate k) :=
  generalizedCliffordGateSet ∪ {⟨2, swapGate⟩}

private def permMatrixGL {n : ℕ} (π : Equiv.Perm (Fin n)) : GL (Fin n) (ZMod 2) where
  val := Matrix.of fun i j => if i = π j then 1 else 0
  inv := Matrix.of fun i j => if i = π.symm j then 1 else 0
  val_inv := by
    ext i j; rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (π.symm i)]
    · by_cases hij : i = j
      · subst hij; simp
      · have hne : π.symm i ≠ π.symm j := fun h => hij (π.symm.injective h)
        simp [hij, hne]
    · intro k _ hk; have hne : i ≠ π k := fun h => hk (by rw [h, Equiv.symm_apply_apply])
      simp [hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  inv_val := by
    ext i j; rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (π i)]
    · by_cases hij : i = j
      · subst hij; simp
      · have hne : π i ≠ π j := fun h => hij (π.injective h)
        simp [hij, hne]
    · intro k _ hk; have hne : i ≠ π.symm k := fun h => hk (by rw [h, Equiv.apply_symm_apply])
      simp [hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm

private theorem placeTwo_swapGate_eq_linearPerm {n : ℕ} {a b : Fin n} (h : a ≠ b) :
    (placeTwo swapGate a b h).matrix = linearPermUnitary (permMatrixGL (Equiv.swap a b)) := by
  apply Subtype.ext; ext y x
  rw [placeTwo_matrix_apply, linearPermUnitary_apply, swapGate, Gate.ofPerm_apply]
  have hact : applyBinMat (permMatrixGL (Equiv.swap a b)).val x = x ∘ Equiv.swap a b := by
    funext i; apply boolToZMod2.injective
    rw [applyBinMat_apply, Matrix.mulVec, dotProduct, Finset.sum_eq_single (Equiv.swap a b i)]
    · simp [permMatrixGL, vecToZMod2_apply]
    · intro k _ hk
      have hne : i ≠ Equiv.swap a b k := fun heq =>
        hk (by rw [heq, Equiv.swap_apply_self])
      simp [permMatrixGL, hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [hact]
  have hiff : ((∀ k, k ≠ a → k ≠ b → y k = x k) ∧
      (fun i : Fin 2 => y (if i = 0 then a else b)) =
      (Equiv.piCongrLeft' (fun _ : Fin 2 => Bool) (Equiv.swap (0 : Fin 2) 1))
        (fun i : Fin 2 => x (if i = 0 then a else b))) ↔ y = x ∘ Equiv.swap a b := by
    constructor
    · rintro ⟨hoff, h2⟩
      have h0 : y a = x b := by
        simpa [Equiv.piCongrLeft', Equiv.swap_apply_def] using congrFun h2 0
      have h1 : y b = x a := by
        simpa [Equiv.piCongrLeft', Equiv.swap_apply_def] using congrFun h2 1
      funext k
      by_cases hka : k = a
      · subst hka; simp [h0]
      · by_cases hkb : k = b
        · subst hkb; simp [h1]
        · simp [Equiv.swap_apply_of_ne_of_ne hka hkb, hoff k hka hkb]
    · intro hy; subst hy
      refine ⟨fun k hka hkb => by simp [Equiv.swap_apply_of_ne_of_ne hka hkb], ?_⟩
      funext i; fin_cases i <;> simp [Equiv.piCongrLeft', Equiv.swap_apply_def]
  by_cases hy : y = x ∘ Equiv.swap a b
  · have h' := hiff.mpr hy
    rw [ite_eq_left hy, ite_eq_left h'.1, ite_eq_left h'.2]
  · rw [ite_eq_right hy]
    by_cases h1 : ∀ k, k ≠ a → k ≠ b → y k = x k
    · have h2 : (fun i : Fin 2 => y (if i = 0 then a else b)) ≠
          (Equiv.piCongrLeft' (fun _ : Fin 2 => Bool) (Equiv.swap (0 : Fin 2) 1))
            (fun i : Fin 2 => x (if i = 0 then a else b)) := fun hc => hy (hiff.mp ⟨h1, hc⟩)
      rw [ite_eq_left h1, ite_eq_right h2]
    · rw [ite_eq_right h1]

/-- **Theorem (`thm:lower_bound_clifford`, SWAP-extended gate set)**: even if two-qubit `SWAP`
gates are added to `generalizedCliffordGateSet`, on sufficiently many qubits (all `n ≥ 128`)
there exist Clifford operations requiring commutative depth `4` or more. -/
theorem thm_lower_bound_clifford_with_swap :
    ∃ N : ℕ, ∀ n ≥ N, ∃ U : unitaryGroup (Fin n → Bool) ℂ, IsCliffordUnitary U ∧
      ∀ C : LayeredCircuit generalizedCliffordSwapGateSet n,
        UpToPhase C.matrix U → 4 ≤ C.depth := by
  refine ⟨128, fun n hn => ?_⟩
  classical
  let _ : Fintype (CliffordQuot n) := cliffordQuotFintype n
  let _ : Fintype (CliffordQuot 1) := cliffordQuotFintype 1
  have hlayer_swap : ∀ (L : Circuit n), IsCommutingLayer generalizedCliffordSwapGateSet L →
      ∃ (π : Equiv.Perm (Fin n)) (L' : Circuit n),
        IsCommutingLayer generalizedCliffordGateSet L' ∧
        L.matrix = linearPermUnitary (permMatrixGL π) * L'.matrix := by
    intro L hL
    let isSwap : PlacedGate n → Bool := fun g =>
      decide ((⟨g.arity, g.gate⟩ : Σ k, Gate k) = ⟨2, swapGate⟩)
    let Lsw := L.filter isSwap
    let Lgc := L.filter (fun g => !isSwap g)
    have hsplit : ∀ M : Circuit n, (∀ g ∈ M, g ∈ L) →
        M.matrix = Circuit.matrix (M.filter isSwap) *
          Circuit.matrix (M.filter fun g => !isSwap g) := by
      intro M hM; induction M with
      | nil => simp
      | cons g gs ih =>
        have hgL := hM g List.mem_cons_self
        have hgsL := fun g' h => hM g' (List.mem_cons_of_mem g h)
        have hcomm : Commute (Circuit.matrix (gs.filter fun g' => !isSwap g')) g.matrix := by
          have haux : ∀ K : Circuit n, (∀ g' ∈ K, g' ∈ L) → Commute K.matrix g.matrix := by
            intro K hK; induction K with
            | nil => simp [Commute.one_left]
            | cons k ks ihk =>
              simp only [Circuit.matrix_cons]
              exact (ihk fun g' h => hK g' (List.mem_cons_of_mem k h)).mul_left
                (hL.commute _ (hK k List.mem_cons_self) _ hgL)
          exact haux _ fun g' h => hgsL g' (List.mem_filter.mp h).1
        cases hsw : isSwap g
        · simp only [List.filter_cons, hsw, Bool.false_eq_true, Bool.not_false, ↓reduceIte,
            Circuit.matrix_cons, ih hgsL, mul_assoc]
        · simp only [List.filter_cons, hsw, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            Circuit.matrix_cons, ih hgsL]
          calc Circuit.matrix (gs.filter isSwap) *
                Circuit.matrix (gs.filter fun g' => !isSwap g') * g.matrix
              = Circuit.matrix (gs.filter isSwap) *
                  (Circuit.matrix (gs.filter fun g' => !isSwap g') * g.matrix) := by
                simp only [mul_assoc]
            _ = Circuit.matrix (gs.filter isSwap) *
                  (g.matrix * Circuit.matrix (gs.filter fun g' => !isSwap g')) := by
                rw [hcomm.eq]
            _ = _ := by simp only [mul_assoc]
    have hLgc_comm : IsCommutingLayer generalizedCliffordGateSet Lgc := by
      refine ⟨fun g hg => ?_, fun g₁ h₁ g₂ h₂ =>
        hL.commute g₁ (List.mem_filter.mp h₁).1 g₂ (List.mem_filter.mp h₂).1⟩
      have hm := List.mem_filter.mp hg
      have hnot : (⟨g.arity, g.gate⟩ : Σ k, Gate k) ≠ ⟨2, swapGate⟩ := by
        have h2 := hm.2
        simp only [isSwap, Bool.not_eq_true', decide_eq_false_iff_not] at h2
        exact h2
      rcases hL.isOver g hm.1 with hgc | hsw
      · exact hgc
      · exact absurd (Set.mem_singleton_iff.mp hsw) hnot
    have hLsw_perm : ∀ K : Circuit n, (∀ g ∈ K, isSwap g = true) →
        ∃ π : Equiv.Perm (Fin n), K.matrix = linearPermUnitary (permMatrixGL π) := by
      intro K hK; induction K with
      | nil =>
        refine ⟨Equiv.refl _, ?_⟩
        have h1 : permMatrixGL (Equiv.refl (Fin n)) = 1 := by
          apply Units.ext; ext i j
          by_cases hij : i = j <;> simp [permMatrixGL, hij]
        rw [h1, linearPermUnitary_one]; simp
      | cons g gs ih =>
        rcases ih (fun g' h => hK g' (List.mem_cons_of_mem g h)) with ⟨π, hπ⟩
        have hg : (⟨g.arity, g.gate⟩ : Σ k, Gate k) = ⟨2, swapGate⟩ :=
          of_decide_eq_true (hK g List.mem_cons_self)
        cases g with
        | mk arity gate wires =>
          simp only [Sigma.mk.inj_iff] at hg
          rcases hg with ⟨rfl, hgate_eq⟩
          have hgate' : gate = swapGate := eq_of_heq hgate_eq
          subst hgate'
          have hne : wires 0 ≠ wires 1 := fun h => by have := wires.injective h; simp at this
          have hpeq : (PlacedGate.mk 2 swapGate wires).matrix =
              (placeTwo swapGate (wires 0) (wires 1) hne).matrix :=
            placedGate2_matrix_eq_placeTwo swapGate wires
          refine ⟨π * Equiv.swap (wires 0) (wires 1), ?_⟩
          have hmul : permMatrixGL (π * Equiv.swap (wires 0) (wires 1)) =
              permMatrixGL π * permMatrixGL (Equiv.swap (wires 0) (wires 1)) := by
            apply Units.ext; ext i j
            rw [Units.val_mul, Matrix.mul_apply]
            simp only [permMatrixGL, Matrix.of_apply, Equiv.Perm.mul_apply]
            rw [Finset.sum_eq_single (Equiv.swap (wires 0) (wires 1) j)]
            · by_cases h : i = π ((Equiv.swap (wires 0) (wires 1)) j) <;> simp [h]
            · intro k _ hk; simp [hk]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          rw [Circuit.matrix_cons, hπ, hpeq, placeTwo_swapGate_eq_linearPerm,
            ← linearPermUnitary_mul, ← hmul]
    rcases hLsw_perm Lsw (fun g hg => (List.mem_filter.mp hg).2) with ⟨π, hπ⟩
    exact ⟨π, Lgc, hLgc_comm, (hsplit L fun _ h => h).trans (by rw [hπ])⟩
  rcases card_clifford_image_depth_size_le n 1 (n * (n - 1) / 2) (by decide) with
    ⟨Tgc, hTgc_c, hTgc_m⟩
  rw [Nat.mul_one, Nat.one_mul, Nat.sum_range_choose] at hTgc_c
  let LayerCode := Equiv.Perm (Fin n) × {q : CliffordQuot n // q ∈ Tgc}
  let evalLC : LayerCode → unitaryGroup (Fin n → Bool) ℂ := fun ⟨π, q⟩ =>
    linearPermUnitary (permMatrixGL π) * (Quotient.out q.1).1
  have hevalLC_cl : ∀ lc : LayerCode, IsCliffordUnitary (evalLC lc) := fun ⟨π, q⟩ =>
    (hasSymplecticAction_linearPermUnitary (permMatrixGL π)).isCliffordUnitary.mul
      (Quotient.out q.1).2
  let evalSeq : (Σ d : Fin 4, Fin d.val → LayerCode) → CliffordQuot n := fun ⟨d, f⟩ =>
    toCliffordQuot (List.ofFn fun i : Fin d.val => evalLC (f i)).reverse.prod (by
      have hprod_cl : ∀ L : List (unitaryGroup (Fin n → Bool) ℂ),
          (∀ U ∈ L, IsCliffordUnitary U) → IsCliffordUnitary L.prod := by
        intro L hL; induction L with
        | nil => exact IsCliffordUnitary.one n
        | cons U Us ih =>
          exact (hL U List.mem_cons_self).mul (ih fun V h => hL V (List.mem_cons_of_mem U h))
      apply hprod_cl; intro U hU
      rw [List.mem_reverse, List.mem_ofFn] at hU
      rcases hU with ⟨i, rfl⟩; exact hevalLC_cl (f i))
  have hperm_le : Fintype.card (Equiv.Perm (Fin n)) ≤ n ^ n := by
    have hinj : Function.Injective (fun π : Equiv.Perm (Fin n) => (π : Fin n → Fin n)) :=
      DFunLike.coe_injective
    calc Fintype.card (Equiv.Perm (Fin n))
        ≤ Fintype.card (Fin n → Fin n) := Fintype.card_le_of_injective _ hinj
      _ = n ^ n := by rw [Fintype.card_fun, Fintype.card_fin]
  have hlc_le : Fintype.card LayerCode ≤ n ^ n * (24 ^ n * 3 ^ n * 2 ^ (n * (n - 1) / 2)) := by
    rw [Fintype.card_prod, Fintype.card_coe]
    exact Nat.mul_le_mul hperm_le hTgc_c
  have hn_pow : n ≤ 2 ^ (n / 16) := by
    have haux : ∀ k : ℕ, 8 ≤ k → 16 * (k + 1) ≤ 2 ^ k := by
      intro k hk
      induction k with
      | zero => omega
      | succ m ih =>
        by_cases hm : m = 7
        · subst hm; decide
        · have hm8 : 8 ≤ m := by omega
          have h1 := ih hm8
          rw [pow_succ']
          omega
    have hk : 8 ≤ n / 16 := by omega
    have h1 := haux (n / 16) hk
    omega
  have hlc_pow : Fintype.card LayerCode ≤ 2 ^ (n * (n / 16) + 7 * n + n * (n - 1) / 2) := by
    have h1 : n ^ n ≤ 2 ^ (n * (n / 16)) := by
      calc n ^ n ≤ (2 ^ (n / 16)) ^ n := Nat.pow_le_pow_left hn_pow n
        _ = 2 ^ (n * (n / 16)) := by rw [← pow_mul, mul_comm]
    have h2 : 24 ^ n * 3 ^ n ≤ 2 ^ (7 * n) := by
      calc 24 ^ n * 3 ^ n ≤ (2 ^ 5) ^ n * (2 ^ 2) ^ n :=
            Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) n) (Nat.pow_le_pow_left (by decide) n)
        _ = 2 ^ (7 * n) := by rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring
    calc Fintype.card LayerCode
        ≤ n ^ n * (24 ^ n * 3 ^ n * 2 ^ (n * (n - 1) / 2)) := hlc_le
      _ ≤ 2 ^ (n * (n / 16)) * (2 ^ (7 * n) * 2 ^ (n * (n - 1) / 2)) :=
          Nat.mul_le_mul h1 (Nat.mul_le_mul_right _ h2)
      _ = 2 ^ (n * (n / 16) + 7 * n + n * (n - 1) / 2) := by
          rw [← pow_add, ← pow_add]; congr 1; ring
  have hdom_lt : Fintype.card (Σ d : Fin 4, Fin d.val → LayerCode) <
      Fintype.card (CliffordQuot n) := by
    set E := n * (n / 16) + 7 * n + n * (n - 1) / 2
    have hdom_le : Fintype.card (Σ d : Fin 4, Fin d.val → LayerCode) ≤ 4 * (2 ^ E) ^ 3 := by
      rw [Fintype.card_sigma]
      have h1 : ∀ d : Fin 4, Fintype.card (Fin d.val → LayerCode) ≤ (2 ^ E) ^ 3 := by
        intro d; rw [Fintype.card_fun, Fintype.card_fin]
        calc (Fintype.card LayerCode) ^ d.val
            ≤ (2 ^ E) ^ d.val := Nat.pow_le_pow_left hlc_pow d.val
          _ ≤ (2 ^ E) ^ 3 := Nat.pow_le_pow_right (Nat.one_le_pow _ 2 (by decide)) (by omega)
      calc ∑ d : Fin 4, Fintype.card (Fin d.val → LayerCode)
          ≤ ∑ _d : Fin 4, (2 ^ E) ^ 3 := Finset.sum_le_sum fun d _ => h1 d
        _ = 4 * (2 ^ E) ^ 3 := by simp
    have hlow := card_cliffordQuot_lower n
    have h8 : 8 * (2 ^ E) ^ 3 ≤ 2 ^ (2 * n * n + 3 * n) := by
      rw [show (8 : ℕ) = 2 ^ 3 by decide, ← pow_mul, ← pow_add]
      refine Nat.pow_le_pow_right (by decide) ?_
      have hd16 : 16 * (n / 16) ≤ n := Nat.mul_div_le n 16
      have hd2 : 2 * (n * (n - 1) / 2) ≤ n * (n - 1) := Nat.mul_div_le _ 2
      have hnn : n * (n - 1) ≤ n * n := Nat.mul_le_mul_left n (Nat.sub_le n 1)
      have h2nn : 2 * n * n = 2 * (n * n) := by ring
      have hquad : 48 + 288 * n ≤ 5 * (n * n) := by nlinarith
      dsimp only [E]
      have h16E : 16 * (n * (n / 16)) ≤ n * n := by
        calc 16 * (n * (n / 16)) = n * (16 * (n / 16)) := by ring
          _ ≤ n * n := Nat.mul_le_mul_left n hd16
      omega
    omega
  have himg_lt : (Finset.univ.image evalSeq).card <
      (Finset.univ : Finset (CliffordQuot n)).card :=
    lt_of_le_of_lt Finset.card_image_le (by simpa using hdom_lt)
  rcases Finset.exists_mem_notMem_of_card_lt_card himg_lt with ⟨qU, _, hqU_not⟩
  refine ⟨(Quotient.out qU).1, (Quotient.out qU).2, ?_⟩
  intro C hCU
  by_contra hlt4
  push Not at hlt4
  rw [LayeredCircuit.depth_eq_layers_length] at hlt4
  have hcode : ∀ i : Fin C.layers.length,
      ∃ lc : LayerCode, UpToPhase (C.layers.get i).matrix (evalLC lc) := by
    intro i
    rcases hlayer_swap (C.layers.get i) (C.isCommuting _ (List.get_mem _ i)) with
      ⟨π, L', hL', hmat⟩
    let C1 : LayeredCircuit generalizedCliffordGateSet n := LayeredCircuit.single L' hL'
    have hL'_cl : IsCliffordUnitary L'.matrix := by
      rcases generalizedCliffordLayer_decomp hL' with ⟨ax, f, E, hf, _, hdec⟩
      rw [hdec]
      exact ((isCliffordUnitary_singleQubitLayer _ fun q =>
        isCliffordUnitary_of_mem_singleQubitCliffordGroup
          (inv_mem (axisToZ_mem_singleQubitCliffordGroup _))).mul
        (isCliffordUnitary_czEdgeMat E)).mul
        (isCliffordUnitary_singleQubitLayer _ fun q =>
          isCliffordUnitary_of_mem_singleQubitCliffordGroup
            (mul_mem (axisToZ_mem_singleQubitCliffordGroup _) (hf q)))
    have hmem := hTgc_m C1 (LayeredCircuit.depth_single L' hL') (Or.inr (by simp)) L'.matrix hL'_cl
      (by simp [C1, UpToPhase.refl])
    refine ⟨(π, ⟨toCliffordQuot L'.matrix hL'_cl, hmem⟩), ?_⟩
    rw [hmat]
    have hup : UpToPhase L'.matrix (Quotient.out (toCliffordQuot L'.matrix hL'_cl)).1 :=
      ((toCliffordQuot_eq_iff _ _).mp (toCliffordQuot_out (toCliffordQuot L'.matrix hL'_cl))).symm
    exact (UpToPhase.refl _).mul hup
  choose f hf using hcode
  have hprod_up : ∀ (Ls : List (Circuit n)) (Us : List (unitaryGroup (Fin n → Bool) ℂ)),
      Ls.length = Us.length →
      (∀ (k : ℕ) (h1 : k < Ls.length) (h2 : k < Us.length),
        UpToPhase (Ls[k]'h1).matrix (Us[k]'h2)) →
      UpToPhase (Circuit.matrix Ls.flatten) Us.reverse.prod := by
    intro Ls; induction Ls with
    | nil =>
      intro Us hlen _; cases Us with
      | nil => simp [UpToPhase.refl]
      | cons _ _ => simp at hlen
    | cons L Ls ih =>
      intro Us hlen hget; cases Us with
      | nil => simp at hlen
      | cons U Us =>
        simp only [List.flatten_cons, Circuit.matrix_append, List.reverse_cons, List.prod_append,
          List.prod_singleton]
        have h0 := hget 0 (by simp) (by simp)
        simp only [List.getElem_cons_zero] at h0
        exact (ih Us (Nat.succ.inj hlen) fun k h1 h2 =>
          hget (k + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2)).mul h0
  have hC_up : UpToPhase C.matrix
      (List.ofFn fun i : Fin C.layers.length => evalLC (f i)).reverse.prod := by
    rw [LayeredCircuit.matrix_eq_flatten]
    apply hprod_up C.layers (List.ofFn fun i : Fin C.layers.length => evalLC (f i)) (by simp)
    intro k h1 h2
    simpa using hf ⟨k, h1⟩
  have hqeq : evalSeq ⟨⟨C.layers.length, hlt4⟩, f⟩ = qU := by
    rw [← toCliffordQuot_out qU]
    exact (toCliffordQuot_eq_iff _ _).mpr (hC_up.symm.trans hCU)
  apply hqU_not
  exact Finset.mem_image.mpr ⟨⟨⟨C.layers.length, hlt4⟩, f⟩, Finset.mem_univ _, hqeq⟩

/-! ### Part 6: Depth–size tradeoff (final unlabeled theorem of Section 4.3) -/

/-- **Unlabeled Final Theorem of Section 4.3**: for every `n : ℕ`, there exists an `n`-qubit
Clifford operation `U` for which every Clifford circuit `C` over `generalizedCliffordGateSet`
implementing `U` (up to global phase) requires commutative depth `d ≥ n / 5` or at least
`n^2 / (2 * (1 + log₂ d))` two-qubit gates. -/
theorem thm_clifford_depth_size_tradeoff (n : ℕ) :
    ∃ U : unitaryGroup (Fin n → Bool) ℂ, IsCliffordUnitary U ∧
      ∀ C : LayeredCircuit generalizedCliffordGateSet n,
        UpToPhase C.matrix U →
        (n : ℝ) / 5 ≤ (C.depth : ℝ) ∨
          (n : ℝ) ^ 2 / (2 * (1 + Real.logb 2 (C.depth : ℝ))) ≤ (C.twoQubitSize : ℝ) := by
  classical
  let _ : Fintype (CliffordQuot n) := cliffordQuotFintype n
  by_cases hn0 : n = 0
  · subst hn0
    refine ⟨1, IsCliffordUnitary.one 0, fun C _ => Or.inl ?_⟩
    simp
  · by_cases hn5 : n ≤ 5
    · have hcard : 1 < (Finset.univ : Finset (CliffordQuot n)).card := by
        rw [Finset.card_univ]
        have hlow := card_cliffordQuot_lower n
        have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
        have hge : 2 ^ 5 ≤ 2 ^ (2 * n * n + 3 * n) :=
          Nat.pow_le_pow_right (by decide) (by nlinarith)
        omega
      let T0 : Finset (CliffordQuot n) := {toCliffordQuot 1 (IsCliffordUnitary.one n)}
      have hlt : T0.card < (Finset.univ : Finset (CliffordQuot n)).card := by
        simpa [T0] using hcard
      rcases Finset.exists_mem_notMem_of_card_lt_card hlt with ⟨qU, _, hqnot⟩
      refine ⟨(Quotient.out qU).1, (Quotient.out qU).2, fun C hCU => ?_⟩
      by_cases hd : (n : ℝ) / 5 ≤ (C.depth : ℝ)
      · exact Or.inl hd
      · exfalso
        push Not at hd
        have hd0 : C.depth = 0 := by
          have : (C.depth : ℝ) < 1 := lt_of_lt_of_le hd (by
            have : (n : ℝ) ≤ 5 := by exact_mod_cast hn5
            linarith)
          have : C.depth < 1 := by exact_mod_cast this
          omega
        have hnil : C.layers = [] :=
          List.eq_nil_of_length_eq_zero ((LayeredCircuit.depth_eq_layers_length C).symm.trans hd0)
        have hC1 : C.matrix = 1 := by simp [LayeredCircuit.matrix_eq_flatten, hnil]
        rw [hC1] at hCU
        have heq : qU = toCliffordQuot 1 (IsCliffordUnitary.one n) := by
          rw [← toCliffordQuot_out qU]
          exact (toCliffordQuot_eq_iff _ _).mpr hCU.symm
        exact hqnot (by simp [T0, heq])
    · have hn6 : 6 ≤ n := by omega
      let sBound : ℕ → ℕ := fun d =>
        Nat.floor ((n : ℝ) ^ 2 / (2 * (1 + Real.logb 2 (d : ℝ))))
      let Dset : Finset ℕ := (Finset.range n).filter fun d => 1 ≤ d ∧ 5 * d < n
      have hT : ∀ d : ℕ, 1 ≤ d → ∃ T : Finset (CliffordQuot n),
          T.card ≤ 24 ^ (n * d) * 3 ^ n *
            (∑ k ∈ Finset.range (sBound d + 1), Nat.choose (d * (n * (n - 1) / 2)) k) ∧
          ∀ C : LayeredCircuit generalizedCliffordGateSet n,
            C.depth = d → C.twoQubitSize ≤ sBound d →
            ∀ (U : unitaryGroup (Fin n → Bool) ℂ) (hU : IsCliffordUnitary U),
              UpToPhase C.matrix U → toCliffordQuot U hU ∈ T := fun d hd => by
        rcases card_clifford_image_depth_size_le n d (sBound d) hd with ⟨T, hTc, hTm⟩
        exact ⟨T, hTc, fun C hCd hCs U hU hCU => hTm C hCd (Or.inl hCs) U hU hCU⟩
      let Td : ℕ → Finset (CliffordQuot n) := fun d =>
        if hd : 1 ≤ d then Classical.choose (hT d hd) else ∅
      let T0 : Finset (CliffordQuot n) := {toCliffordQuot 1 (IsCliffordUnitary.one n)}
      let Tall : Finset (CliffordQuot n) := T0 ∪ Dset.biUnion Td
      have hTd_le : ∀ d ∈ Dset, (Td d).card ≤ 2 ^ (2 * n * n + n) := by
        intro d hd
        have hd' := (Finset.mem_filter.mp hd).2
        have hd1 : 1 ≤ d := hd'.1
        have h5d : 5 * d < n := hd'.2
        have hspec := (Classical.choose_spec (hT d hd1)).1
        have hs_real : (sBound d : ℝ) ≤ (n : ℝ) ^ 2 / (2 * (1 + Real.logb 2 (d : ℝ))) := by
          apply Nat.floor_le
          have hlog : 0 ≤ Real.logb 2 (d : ℝ) :=
            Real.logb_nonneg (by norm_num) (by exact_mod_cast hd1)
          positivity
        have hbin := sum_choose_le_two_pow n d (sBound d) hd1 hs_real
        have h24 : 24 ^ (n * d) ≤ 2 ^ (n * n - n) := by
          have h5dn : 5 * (n * d) ≤ n * n - n := by
            have h1 : 5 * d + 1 ≤ n := by omega
            have h2 : n * (5 * d + 1) ≤ n * n := Nat.mul_le_mul_left n h1
            have h3 : n * (5 * d) + n ≤ n * n := by linarith
            have h4 : 5 * (n * d) = n * (5 * d) := by ring
            omega
          calc 24 ^ (n * d) ≤ (2 ^ 5) ^ (n * d) := Nat.pow_le_pow_left (by decide) _
            _ = 2 ^ (5 * (n * d)) := (pow_mul 2 5 _).symm
            _ ≤ 2 ^ (n * n - n) := Nat.pow_le_pow_right (by decide) h5dn
        have h3 : 3 ^ n ≤ 2 ^ (2 * n) := by
          calc 3 ^ n ≤ (2 ^ 2) ^ n := Nat.pow_le_pow_left (by decide) n
            _ = 2 ^ (2 * n) := (pow_mul 2 2 n).symm
        have hTd_eq : Td d = Classical.choose (hT d hd1) := dite_eq_left hd1
        rw [hTd_eq]
        calc (Classical.choose (hT d hd1)).card
            ≤ 24 ^ (n * d) * 3 ^ n *
                (∑ k ∈ Finset.range (sBound d + 1), Nat.choose (d * (n * (n - 1) / 2)) k) := hspec
          _ ≤ 2 ^ (n * n - n) * 2 ^ (2 * n) * 2 ^ (n * n) :=
              Nat.mul_le_mul (Nat.mul_le_mul h24 h3) hbin
          _ = 2 ^ (2 * n * n + n) := by
              rw [← pow_add, ← pow_add]
              congr 1
              have : n ≤ n * n := Nat.le_mul_self n
              have h2nn : 2 * n * n = 2 * (n * n) := by ring
              omega
      have hDcard : Dset.card ≤ n - 1 := by
        have hsub : Dset ⊆ (Finset.range n).erase 0 := by
          intro d hd
          have hm := Finset.mem_filter.mp hd
          exact Finset.mem_erase.mpr ⟨by omega, hm.1⟩
        have h0mem : (0 : ℕ) ∈ Finset.range n := Finset.mem_range.mpr (by omega)
        calc Dset.card ≤ ((Finset.range n).erase 0).card := Finset.card_le_card hsub
          _ = n - 1 := by rw [Finset.card_erase_of_mem h0mem, Finset.card_range]
      have hTall_le : Tall.card ≤ 2 ^ (2 * n * n + 2 * n) := by
        have h1 : Tall.card ≤ 1 + (n - 1) * 2 ^ (2 * n * n + n) := by
          calc Tall.card ≤ T0.card + (Dset.biUnion Td).card := Finset.card_union_le _ _
            _ ≤ 1 + ∑ d ∈ Dset, (Td d).card := by
                simp only [T0, Finset.card_singleton]
                exact Nat.add_le_add_left Finset.card_biUnion_le 1
            _ ≤ 1 + ∑ _d ∈ Dset, 2 ^ (2 * n * n + n) :=
                Nat.add_le_add_left (Finset.sum_le_sum hTd_le) 1
            _ = 1 + Dset.card * 2 ^ (2 * n * n + n) := by simp
            _ ≤ 1 + (n - 1) * 2 ^ (2 * n * n + n) :=
                Nat.add_le_add_left (Nat.mul_le_mul_right _ hDcard) 1
        have hn_le : n ≤ 2 ^ n := Nat.le_of_lt Nat.lt_two_pow_self
        have h2 : 1 + (n - 1) * 2 ^ (2 * n * n + n) ≤ n * 2 ^ (2 * n * n + n) := by
          have hpos : 1 ≤ 2 ^ (2 * n * n + n) := Nat.one_le_pow _ 2 (by decide)
          have hsplit : n * 2 ^ (2 * n * n + n) =
              2 ^ (2 * n * n + n) + (n - 1) * 2 ^ (2 * n * n + n) := by
            cases n with
            | zero => omega
            | succ k => simp [Nat.add_mul, add_comm]
          omega
        calc Tall.card ≤ n * 2 ^ (2 * n * n + n) := le_trans h1 h2
          _ ≤ 2 ^ n * 2 ^ (2 * n * n + n) := Nat.mul_le_mul_right _ hn_le
          _ = 2 ^ (2 * n * n + 2 * n) := by rw [← pow_add]; congr 1; ring
      have hlt : Tall.card < (Finset.univ : Finset (CliffordQuot n)).card := by
        rw [Finset.card_univ]
        have hlow := card_cliffordQuot_lower n
        have h2Tall : 2 * Tall.card ≤ 2 ^ (2 * n * n + 3 * n) := by
          calc 2 * Tall.card ≤ 2 * 2 ^ (2 * n * n + 2 * n) := Nat.mul_le_mul_left 2 hTall_le
            _ = 2 ^ (2 * n * n + 2 * n + 1) := by rw [pow_succ']
            _ ≤ 2 ^ (2 * n * n + 3 * n) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      rcases Finset.exists_mem_notMem_of_card_lt_card hlt with ⟨qU, _, hqnot⟩
      refine ⟨(Quotient.out qU).1, (Quotient.out qU).2, fun C hCU => ?_⟩
      by_contra hboth
      push Not at hboth
      rcases hboth with ⟨hd_lt, hs_lt⟩
      have hmem_all : qU ∈ Tall := by
        rw [← toCliffordQuot_out qU]
        by_cases hd0 : C.depth = 0
        · have hnil : C.layers = [] :=
            List.eq_nil_of_length_eq_zero ((LayeredCircuit.depth_eq_layers_length C).symm.trans hd0)
          have hC1 : C.matrix = 1 := by simp [LayeredCircuit.matrix_eq_flatten, hnil]
          rw [hC1] at hCU
          have heq : toCliffordQuot (Quotient.out qU).1 (Quotient.out qU).2 =
              toCliffordQuot 1 (IsCliffordUnitary.one n) :=
            (toCliffordQuot_eq_iff _ _).mpr hCU.symm
          rw [heq]; exact Finset.mem_union_left _ (by simp [T0])
        · have hd1 : 1 ≤ C.depth := by omega
          have h5d : 5 * C.depth < n := by
            have : (5 : ℝ) * (C.depth : ℝ) < (n : ℝ) := by linarith
            exact_mod_cast this
          have hd_mem : C.depth ∈ Dset :=
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hd1, h5d⟩
          have hs_le : C.twoQubitSize ≤ sBound C.depth := by
            exact Nat.le_floor (le_of_lt hs_lt)
          have hmem_d := (Classical.choose_spec (hT C.depth hd1)).2 C rfl hs_le
            (Quotient.out qU).1 (Quotient.out qU).2 hCU
          have hTd_eq : Td C.depth = Classical.choose (hT C.depth hd1) := dite_eq_left hd1
          rw [← hTd_eq] at hmem_d
          exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨C.depth, hd_mem, hmem_d⟩)
      exact hqnot hmem_all

/-- **Corollary (`O(1)` commutative depth requires `Ω(n^2)` gates)**: for any fixed commutative
depth bound `D ≥ 1`, there exist `c > 0` and `N₀` such that for all `n ≥ N₀`, some `n`-qubit
Clifford operation requires at least `c * n^2` two-qubit gates (hence total size `≥ c * n^2`) in
any Clifford circuit of commutative depth at most `D`. -/
theorem cor_clifford_const_depth_size {D : ℕ} (hD : 1 ≤ D) :
    ∃ (c : ℝ) (N₀ : ℕ), 0 < c ∧ ∀ n ≥ N₀,
      ∃ U : unitaryGroup (Fin n → Bool) ℂ, IsCliffordUnitary U ∧
        ∀ C : LayeredCircuit generalizedCliffordGateSet n,
          UpToPhase C.matrix U → C.depth ≤ D →
          c * (n : ℝ) ^ 2 ≤ (C.twoQubitSize : ℝ) ∧ c * (n : ℝ) ^ 2 ≤ (C.size : ℝ) := by
  have hlogD : 0 ≤ Real.logb 2 (D : ℝ) := Real.logb_nonneg (by norm_num) (by exact_mod_cast hD)
  have hden_pos : 0 < 2 * (1 + Real.logb 2 (D : ℝ)) := by linarith
  refine ⟨1 / (2 * (1 + Real.logb 2 (D : ℝ))), 5 * D + 1, by positivity, fun n hn => ?_⟩
  rcases thm_clifford_depth_size_tradeoff n with ⟨U, hU, hlb⟩
  refine ⟨U, hU, fun C hCU hCd => ?_⟩
  have hnot_d : ¬((n : ℝ) / 5 ≤ (C.depth : ℝ)) := by
    have h1 : (5 * D + 1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h2 : (C.depth : ℝ) ≤ (D : ℝ) := by exact_mod_cast hCd
    linarith
  have hs := (hlb C hCU).resolve_left hnot_d
  have hlog_le : Real.logb 2 (C.depth : ℝ) ≤ Real.logb 2 (D : ℝ) := by
    by_cases hd0 : C.depth = 0
    · rw [hd0, Nat.cast_zero, Real.logb_zero]; exact hlogD
    · have hd1 : (0 : ℝ) < (C.depth : ℝ) := by exact_mod_cast (show 0 < C.depth by omega)
      exact Real.logb_le_logb_of_le (by norm_num) hd1 (by exact_mod_cast hCd)
  have hden_C_pos : 0 < 2 * (1 + Real.logb 2 (C.depth : ℝ)) := by
    by_cases hd0 : C.depth = 0
    · rw [hd0, Nat.cast_zero, Real.logb_zero]; norm_num
    · have hlogC : 0 ≤ Real.logb 2 (C.depth : ℝ) :=
        Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ C.depth by omega))
      linarith
  have h2q : 1 / (2 * (1 + Real.logb 2 (D : ℝ))) * (n : ℝ) ^ 2 ≤ (C.twoQubitSize : ℝ) := by
    calc 1 / (2 * (1 + Real.logb 2 (D : ℝ))) * (n : ℝ) ^ 2
        = (n : ℝ) ^ 2 / (2 * (1 + Real.logb 2 (D : ℝ))) := by ring
      _ ≤ (n : ℝ) ^ 2 / (2 * (1 + Real.logb 2 (C.depth : ℝ))) :=
          div_le_div_of_nonneg_left (by positivity) hden_C_pos (by linarith)
      _ ≤ (C.twoQubitSize : ℝ) := hs
  refine ⟨h2q, le_trans h2q ?_⟩
  exact_mod_cast C.twoQubitSize_le_size

end Papers.arxiv_2510_04921
