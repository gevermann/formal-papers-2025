module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel C. Gutekunst, "Circulant TSP:
   Vertices of the Edge-Length Polytope and Superpolynomial Lower Bounds", arXiv:2506.10758
   (v1), https://arxiv.org/abs/2506.10758. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_10758.Defs

import PaperLib.Combinatorics.SimpleGraph.CayleyHamiltonian

/-!
# Circulant Components, Minimum-Cost Hamiltonian Paths, and BLG Cycle Extensions

This module formalizes the connected-component and Hamiltonicity structure of prefix circulant
graphs, Bach–Luby–Goldwasser's minimum-cost Hamiltonian path theorem (divisibility lower bound and
recursive copy-and-translate path construction), and the parity-two cycle extension in Samuel C.
Gutekunst, *"Circulant TSP: Vertices of the Edge-Length Polytope and Superpolynomial Lower Bounds"*
(`arXiv:2506.10758v1`), proved under standard Lean axioms.

## Source correspondence

`main.tex` (`arXiv:2506.10758v1`): Section 2.2 (`\label{sec:HPaths}`,
lines 452–462) and Section 5 (`\label{sec:lb}`, lines 764–893, 902).
-/

public section

open Finset SimpleGraph

namespace Papers.arxiv_2506_10758

/-- The prefix set of the first `k` edge-length indices ordered by `φ`. -/
def prefixLengthSet (n : ℕ) (φ : Equiv.Perm (Fin (n / 2))) (k : ℕ) : Finset (Fin (n / 2)) :=
  Finset.univ.filter fun i : Fin (n / 2) ↦ (φ.symm i).val < k

/-- Definitional unfolding of `prefixLengthSet`. -/
theorem prefixLengthSet_def (n : ℕ) (φ : Equiv.Perm (Fin (n / 2))) (k : ℕ) :
    prefixLengthSet n φ k = Finset.univ.filter fun i : Fin (n / 2) ↦ (φ.symm i).val < k := by rfl

@[simp, grind =]
theorem mem_prefixLengthSet_iff {n k : ℕ} {φ : Equiv.Perm (Fin (n / 2))} {i : Fin (n / 2)} :
    i ∈ prefixLengthSet n φ k ↔ (φ.symm i).val < k := by simp [prefixLengthSet_def]

@[simp, grind =]
theorem prefixLengthSet_zero (n : ℕ) (φ : Equiv.Perm (Fin (n / 2))) :
    prefixLengthSet n φ 0 = ∅ := by ext i; simp

theorem prefixLengthSet_succ_of_lt {n k : ℕ} (φ : Equiv.Perm (Fin (n / 2))) (hk : k < n / 2) :
    prefixLengthSet n φ (k + 1) = insert (φ ⟨k, hk⟩) (prefixLengthSet n φ k) := by
  ext i; simp only [mem_prefixLengthSet_iff, Finset.mem_insert]
  refine ⟨fun hlt ↦ (Nat.lt_succ_iff_lt_or_eq.mp hlt).elim Or.inr fun heq ↦
    Or.inl ((φ.apply_symm_apply i).symm.trans (congrArg φ (Fin.ext heq))), ?_⟩
  rintro (rfl | h); · simp
  omega

theorem prefixLengthSet_of_half_le {n k : ℕ} (φ : Equiv.Perm (Fin (n / 2))) (hk : n / 2 ≤ k) :
    prefixLengthSet n φ k = Finset.univ := by ext i; simp [(φ.symm i).isLt.trans_le hk]

theorem prefixLengthSet_mono {n : ℕ} (φ : Equiv.Perm (Fin (n / 2))) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    prefixLengthSet n φ k₁ ⊆ prefixLengthSet n φ k₂ := fun _ hi ↦
  mem_prefixLengthSet_iff.mpr ((mem_prefixLengthSet_iff.mp hi).trans_le h)

/-- Whenever `a ≤ b`, `gSeq n φ b` divides `gSeq n φ a`. -/
theorem gSeq_dvd_of_le (n : ℕ) (φ : Equiv.Perm (Fin (n / 2))) {a b : ℕ} (hab : a ≤ b) :
    gSeq n φ b ∣ gSeq n φ a := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => simp
  | succ d ih => exact (gSeq_dvd_prev n φ (a + d)).trans (ih (Nat.le_add_right a d))

/-- Every edge length `i.val + 1` with `i ∈ prefixLengthSet n φ k` is divisible by `gSeq n φ k`. -/
theorem gSeq_dvd_of_mem_prefixLengthSet {n k : ℕ} {φ : Equiv.Perm (Fin (n / 2))}
    {i : Fin (n / 2)} (hi : i ∈ prefixLengthSet n φ k) : gSeq n φ k ∣ i.val + 1 := by
  refine (gSeq_dvd_of_le n φ (mem_prefixLengthSet_iff.mp hi)).trans ?_
  rw [gSeq_succ_of_lt φ (φ.symm i).isLt]
  simpa using Nat.gcd_dvd_left ((φ (φ.symm i)).val + 1) (gSeq n φ (φ.symm i).val)

private lemma cycleDist_zero_fin {n j : ℕ} (hn : 2 ≤ n) (hj1 : 1 ≤ j) (hj2 : j ≤ n / 2) :
    cycleDist n ⟨0, by omega⟩ ⟨j, by omega⟩ = j := by
  have : NeZero n := ⟨by omega⟩
  let δ : Fin n := ⟨j, by omega⟩
  have hne : δ ≠ 0 := fun h ↦ by have := congrArg Fin.val h; simp [δ] at this; omega
  have hz : (⟨0, by omega⟩ : Fin n) = 0 := rfl
  rw [hz, cycleDist_def, zero_sub, sub_zero, Fin.val_neg]; simp only [hne, ↓reduceIte, δ]; omega

private lemma reachable_stepAdvance_of_mem {n : ℕ} (hn : 2 ≤ n) {S : Finset (Fin (n / 2))}
    {i : Fin (n / 2)} (hi : i ∈ S) (u : Fin n) :
    ∀ t : ℕ, (circulantLengthGraph n S).Reachable u (stepAdvance (i.val + 1) u t)
  | 0 => by simp
  | t + 1 => by
    have : NeZero n := ⟨by omega⟩
    let δ : Fin n := ⟨i.val + 1, by omega⟩
    let w := stepAdvance (i.val + 1) u t
    have hd : cycleDist n w (w + δ) = cycleDist n 0 δ := by
      simpa [add_comm] using cycleDist_add_right 0 δ w
    have h0 : cycleDist n 0 δ = i.val + 1 :=
      cycleDist_zero_fin hn (by omega) (by have := i.isLt; omega)
    have hadj : (circulantLengthGraph n S).Adj w (w + δ) := circulantLengthGraph_adj_iff.mpr
      ⟨fun h ↦ by have := congrArg Fin.val (show δ = 0 by simpa using h.symm); simp [δ] at this,
        i, hi, hd.trans h0⟩
    rw [stepAdvance_succ (by omega : i.val + 1 < n)]
    exact (reachable_stepAdvance_of_mem hn hi u t).trans hadj.reachable

/-- Edges of `circulantLengthGraph n (prefixLengthSet n φ k)` preserve residues mod `gSeq n φ k`. -/
theorem mod_gSeq_eq_of_adj_prefix {n k : ℕ} {φ : Equiv.Perm (Fin (n / 2))} {u v : Fin n}
    (hadj : (circulantLengthGraph n (prefixLengthSet n φ k)).Adj u v) :
    u.val % gSeq n φ k = v.val % gSeq n φ k := by
  obtain ⟨_, i, hi, hd⟩ := circulantLengthGraph_adj_iff.mp hadj
  exact mod_eq_of_dvd_cycleEdgeLength (gSeq_dvd_n n φ k)
    (hd.symm ▸ gSeq_dvd_of_mem_prefixLengthSet hi)

/-- Vertices of `Fin n` are reachable in `circulantLengthGraph n (prefixLengthSet n φ k)` iff they
are congruent modulo `gSeq n φ k`. -/
theorem reachable_circulantLengthGraph_prefix_iff {n k : ℕ} (φ : Equiv.Perm (Fin (n / 2)))
    {u v : Fin n} : (circulantLengthGraph n (prefixLengthSet n φ k)).Reachable u v ↔
      u.val % gSeq n φ k = v.val % gSeq n φ k := by
  constructor
  · rintro ⟨p⟩; induction p with
    | nil => rfl
    | cons hadj _ ih => exact (mod_gSeq_eq_of_adj_prefix hadj).trans ih
  · induction k generalizing u v with
    | zero =>
      intro hmod; simp only [gSeq_zero, Nat.mod_eq_of_lt u.isLt, Nat.mod_eq_of_lt v.isLt] at hmod
      exact Fin.ext hmod ▸ Reachable.refl _
    | succ k ih =>
      intro hmod; by_cases hk : k < n / 2
      · have hg_pos : 0 < gSeq n φ k := gSeq_pos (by omega) φ k
        let j : ℕ := (φ ⟨k, hk⟩).val + 1
        have hgcd : Nat.gcd (gSeq n φ k) j = gSeq n φ (k + 1) := by
          rw [gSeq_succ_of_lt φ hk, Nat.gcd_comm]
        have hxy : (⟨u.val % gSeq n φ k, Nat.mod_lt _ hg_pos⟩ : Fin (gSeq n φ k)).val %
            Nat.gcd (gSeq n φ k) j = (⟨v.val % gSeq n φ k, Nat.mod_lt _ hg_pos⟩ :
              Fin (gSeq n φ k)).val % Nat.gcd (gSeq n φ k) j := by
          dsimp; rw [Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_left _ _),
            Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_left _ _), hgcd, hmod]
        obtain ⟨t, _, ht⟩ := exists_stepAdvance_eq_of_mod_gcd_eq hxy
        have hw : (stepAdvance j u t).val % gSeq n φ k = v.val % gSeq n φ k := by
          rw [stepAdvance_def] at ht ⊢; dsimp at ht ⊢
          rw [Nat.mod_mod_of_dvd _ (gSeq_dvd_n n φ k), ← Nat.mod_add_mod]; exact congrArg Fin.val ht
        exact (reachable_stepAdvance_of_mem (by omega) (i := φ ⟨k, hk⟩)
          (by rw [prefixLengthSet_succ_of_lt φ hk]; exact Finset.mem_insert_self _ _) u t).trans
          (Reachable.mono (circulantLengthGraph_mono (prefixLengthSet_mono φ (Nat.le_succ k)))
            (ih hw))
      · rw [gSeq_succ_of_ge φ (Nat.not_lt.mp hk)] at hmod
        exact Reachable.mono (circulantLengthGraph_mono (prefixLengthSet_mono φ (Nat.le_succ k)))
          (ih hmod)

private lemma reachable_induce_of_closed {V : Type*} {G : SimpleGraph V} {S : Set V}
    (hclosed : ∀ {a b : V}, G.Adj a b → a ∈ S → b ∈ S) :
    ∀ {a b : V}, G.Walk a b → ∀ (ha : a ∈ S) (hb : b ∈ S), (G.induce S).Reachable ⟨a, ha⟩ ⟨b, hb⟩
  | _, _, Walk.nil, _, _ => Reachable.refl _
  | a, _, Walk.cons (v := w) hadj p, ha, hb =>
    (show (G.induce S).Adj ⟨a, ha⟩ ⟨w, hclosed hadj ha⟩ from hadj).reachable.trans
      (reachable_induce_of_closed hclosed p (hclosed hadj ha) hb)

/-- For `r < gSeq n φ k`, the subgraph of `circulantLengthGraph n (prefixLengthSet n φ k)` induced
on `{v : Fin n | v.val % gSeq n φ k = r}` is connected. -/
theorem connected_induce_circulantLengthGraph_prefix_mod {n k r : ℕ}
    (φ : Equiv.Perm (Fin (n / 2))) (hr : r < gSeq n φ k) :
    ((circulantLengthGraph n (prefixLengthSet n φ k)).induce
      {v : Fin n | v.val % gSeq n φ k = r}).Connected := by
  have hn1 : 1 ≤ n := by
    by_contra! hn0; interval_cases n
    have hz : ∀ m, gSeq 0 φ m = 0 := Nat.rec (by simp) fun _ ih ↦ by simp [ih]
    exact absurd hr (by simp [hz k])
  have : Nonempty {v : Fin n | v.val % gSeq n φ k = r} :=
    ⟨⟨⟨r, lt_of_lt_of_le hr (Nat.le_of_dvd hn1 (gSeq_dvd_n n φ k))⟩, Nat.mod_eq_of_lt hr⟩⟩
  refine Connected.mk fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ ?_
  obtain ⟨p⟩ := (reachable_circulantLengthGraph_prefix_iff φ).mpr (hu.trans hv.symm)
  exact reachable_induce_of_closed
    (fun hadj ha ↦ (mod_gSeq_eq_of_adj_prefix hadj).symm.trans ha) p hu hv

/-- Every residue class `{v : Fin n | v.val % gSeq n φ k = r}` (`r < gSeq n φ k`, `1 ≤ n`) has
cardinality `n / gSeq n φ k`. -/
theorem card_filter_mod_gSeq_eq {n k r : ℕ} (hn : 1 ≤ n) (φ : Equiv.Perm (Fin (n / 2)))
    (hr : r < gSeq n φ k) :
    (Finset.univ.filter fun v : Fin n ↦ v.val % gSeq n φ k = r).card = n / gSeq n φ k := by
  set g := gSeq n φ k
  have hg_pos : 0 < g := gSeq_pos hn φ k
  have hmul : n / g * g = n := Nat.div_mul_cancel (gSeq_dvd_n n φ k)
  symm; rw [← Finset.card_range (n / g)]
  refine Finset.card_bij (fun t ht ↦ ⟨r + t * g, ?_⟩)
    (fun _ _ ↦ by simp [Finset.mem_filter, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr])
    (fun _ _ _ _ heq ↦ Nat.eq_of_mul_eq_mul_right hg_pos
      (Nat.add_left_cancel (congrArg Fin.val heq))) ?_
  · exact (show r + t * g < (t + 1) * g by linarith).trans_le
      ((Nat.mul_le_mul_right g (Finset.mem_range.mp ht)).trans_eq hmul)
  · intro v hv; rw [Finset.mem_filter] at hv
    exact ⟨v.val / g, Finset.mem_range.mpr
      (Nat.div_lt_of_lt_mul (by rw [mul_comm, hmul]; exact v.isLt)),
      Fin.ext (by dsimp; rw [← hv.2, mul_comm, Nat.mod_add_div])⟩

/-- Subtype cardinality form of `card_filter_mod_gSeq_eq`. -/
theorem card_subtype_mod_gSeq_eq {n k r : ℕ} (hn : 1 ≤ n) (φ : Equiv.Perm (Fin (n / 2)))
    (hr : r < gSeq n φ k) : Fintype.card {v : Fin n | v.val % gSeq n φ k = r} = n / gSeq n φ k := by
  rw [Fintype.card_ofFinset (Finset.univ.filter fun v : Fin n ↦ v.val % gSeq n φ k = r)
    (fun v ↦ by simp [Set.mem_ofPred_eq]), card_filter_mod_gSeq_eq hn φ hr]

/-- Bijection between connected components of `circulantLengthGraph n (prefixLengthSet n φ k)` and
residues `Fin (gSeq n φ k)` (`1 ≤ n`). -/
def connectedComponentEquivFinGSeq {n k : ℕ} (hn : 1 ≤ n) (φ : Equiv.Perm (Fin (n / 2))) :
    (circulantLengthGraph n (prefixLengthSet n φ k)).ConnectedComponent ≃ Fin (gSeq n φ k) where
  toFun := ConnectedComponent.lift (fun v ↦ ⟨v.val % gSeq n φ k, Nat.mod_lt _ (gSeq_pos hn φ k)⟩)
    fun _ _ hp _ ↦ Fin.ext ((reachable_circulantLengthGraph_prefix_iff φ).mp ⟨hp⟩)
  invFun r := (circulantLengthGraph n (prefixLengthSet n φ k)).connectedComponentMk
    ⟨r.val, lt_of_lt_of_le r.isLt (Nat.le_of_dvd hn (gSeq_dvd_n n φ k))⟩
  left_inv C := by
    induction C using ConnectedComponent.ind with
    | h v =>
      exact ConnectedComponent.eq.mpr ((reachable_circulantLengthGraph_prefix_iff φ).mpr
        (Nat.mod_eq_of_lt (Nat.mod_lt _ (gSeq_pos hn φ k))))
  right_inv r := Fin.ext (Nat.mod_eq_of_lt r.isLt)

/-- Burkard–Sandholzer component count: for `1 ≤ n`,
`circulantLengthGraph n (prefixLengthSet n φ k)` has `gSeq n φ k` connected components, each of
cardinality `n / gSeq n φ k`. -/
theorem card_connectedComponent_circulantLengthGraph_prefix {n k : ℕ} (hn : 1 ≤ n)
    (φ : Equiv.Perm (Fin (n / 2))) :
    Nat.card (circulantLengthGraph n (prefixLengthSet n φ k)).ConnectedComponent = gSeq n φ k ∧
      ∀ C : (circulantLengthGraph n (prefixLengthSet n φ k)).ConnectedComponent,
        C.supp.ncard = n / gSeq n φ k := by
  refine ⟨by rw [Nat.card_congr (connectedComponentEquivFinGSeq hn φ), Nat.card_fin], fun C ↦ ?_⟩
  induction C using ConnectedComponent.ind with
  | h u =>
    have hsupp : ((circulantLengthGraph n (prefixLengthSet n φ k)).connectedComponentMk u).supp =
        ((Finset.univ.filter fun v : Fin n ↦ v.val % gSeq n φ k = u.val % gSeq n φ k) : Set _) := by
      ext v
      simp [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq,
        reachable_circulantLengthGraph_prefix_iff, eq_comm]
    rw [hsupp, Set.ncard_coe_finset, card_filter_mod_gSeq_eq hn φ (Nat.mod_lt _ (gSeq_pos hn φ k))]

/-- Burkard–Sandholzer Hamiltonicity criterion: for `3 ≤ n`,
`circulantLengthGraph n (prefixLengthSet n φ k)` is Hamiltonian iff `blgStopIndex n φ ≤ k`. -/
theorem circulantLengthGraph_prefix_isHamiltonian_iff {n k : ℕ} (hn : 3 ≤ n)
    (φ : Equiv.Perm (Fin (n / 2))) :
    (circulantLengthGraph n (prefixLengthSet n φ k)).IsHamiltonian ↔ blgStopIndex n φ ≤ k := by
  have : NeZero n := ⟨by omega⟩
  refine ⟨fun hHam ↦ ?_, fun hle ↦ ?_⟩
  · have : Nontrivial (Fin n) := ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩
    obtain ⟨_, hp⟩ := hHam.exists_isHamiltonianCycle (0 : Fin n)
    by_contra! hlt
    have hg2 : 1 < gSeq n φ k := one_lt_gSeq_of_lt_blgStopIndex (by omega) φ hlt
    have hreach := (reachable_circulantLengthGraph_prefix_iff φ).mp
      (hp.connected.preconnected (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩)
    simp only [Nat.zero_mod, Nat.mod_eq_of_lt hg2] at hreach; omega
  · have hg1 : gSeq n φ k = 1 := gSeq_eq_one_of_blgStopIndex_le (by omega) φ hle
    have hconn : (circulantLengthGraph n (prefixLengthSet n φ k)).Connected := Connected.mk
      fun u v ↦ by rw [reachable_circulantLengthGraph_prefix_iff, hg1, Nat.mod_one, Nat.mod_one]
    rw [circulantLengthGraph_eq_addCayley] at hconn ⊢
    exact addCayley_isHamiltonian_of_connected (by simpa using hn) hconn

/-- In any Hamiltonian path `p` on `K_n` (`1 ≤ n`), at most `n - gSeq n φ k` edges have lengths in
`prefixLengthSet n φ k`. -/
theorem sum_prefixLengthSet_edgeLengthVec_le {n : ℕ} (hn : 1 ≤ n) (φ : Equiv.Perm (Fin (n / 2)))
    (k : ℕ) {u v : Fin n} {p : (⊤ : SimpleGraph (Fin n)).Walk u v} (hp : p.IsHamiltonian) :
    ∑ i ∈ prefixLengthSet n φ k, p.edgeLengthVec i ≤ n - gSeq n φ k := by
  refine (Finset.sum_le_sum_of_subset fun i hi ↦ Finset.mem_filter.mpr
    ⟨Finset.mem_univ i, gSeq_dvd_of_mem_prefixLengthSet hi⟩).trans ?_
  simpa [Walk.edgeLengthVec_apply] using
    hp.sum_edgeLengthCount_dvd_le (gSeq_pos hn φ k) (gSeq_dvd_n n φ k)

/-- Indexed prefix bound: for `1 ≤ n`, `k ≤ n / 2`, and any Hamiltonian path `p` on `K_n`, the sum
of `p.edgeLengthVec (φ m)` over the first `k` indices is at most `n - gSeq n φ k`. -/
theorem sum_prefix_perm_edgeLengthVec_le {n k : ℕ} (hn : 1 ≤ n) (φ : Equiv.Perm (Fin (n / 2)))
    (hk : k ≤ n / 2) {u v : Fin n} {p : (⊤ : SimpleGraph (Fin n)).Walk u v}
    (hp : p.IsHamiltonian) :
    (∑ m : Fin k, p.edgeLengthVec (φ (Fin.castLE hk m))) ≤ n - gSeq n φ k := by
  refine (Finset.sum_bij (fun m _ ↦ φ (Fin.castLE hk m)) (fun m _ ↦ by simp [m.isLt])
    (fun _ _ _ _ h ↦ Fin.castLE_injective hk (φ.injective h))
    (fun i hi ↦ ⟨⟨(φ.symm i).val, mem_prefixLengthSet_iff.mp hi⟩, Finset.mem_univ _,
      (congrArg φ (Fin.ext rfl : Fin.castLE hk _ = φ.symm i)).trans (φ.apply_symm_apply i)⟩)
    (fun _ _ ↦ rfl)).trans_le (sum_prefixLengthSet_edgeLengthVec_le hn φ k hp)

section BLGLowerBound

private lemma abel_sum_identity (S W : ℕ → ℝ) :
    ∀ k : ℕ, (∑ m ∈ Finset.range (k + 1), (S (m + 1) - S m) * W m) +
      (∑ m ∈ Finset.range k, S (m + 1) * (W (m + 1) - W m)) = S (k + 1) * W k - S 0 * W 0
  | 0 => by simp; ring
  | k + 1 => by
    rw [Finset.sum_range_succ (fun m ↦ (S (m + 1) - S m) * W m) (k + 1),
      Finset.sum_range_succ (fun m ↦ S (m + 1) * (W (m + 1) - W m)) k]
    linarith [abel_sum_identity S W k]

/-- For `2 ≤ n`, the circulant edge cost of `blgEdgeVec n φ` equals the truncated sum up to
`blgStopIndex n φ`. -/
theorem sum_blgEdgeVec_mul_cost {n : ℕ} (hn : 2 ≤ n) (c : Fin (n / 2) → ℝ)
    (φ : Equiv.Perm (Fin (n / 2))) :
    (∑ i : Fin (n / 2), (blgEdgeVec n φ i : ℝ) * c i) =
      ∑ m : Fin (blgStopIndex n φ), ((gSeq n φ m.val - gSeq n φ (m.val + 1) : ℕ) : ℝ) *
        c (φ (Fin.castLE (blgStopIndex_le_half hn φ) m)) := by
  have hle := blgStopIndex_le_half hn φ
  rw [← Equiv.sum_comp φ]; simp_rw [blgEdgeVec_apply_perm]
  let emb : Fin (blgStopIndex n φ) ↪ Fin (n / 2) := ⟨Fin.castLE hle, Fin.castLE_injective hle⟩
  rw [show (∑ m : Fin (blgStopIndex n φ), ((gSeq n φ m.val - gSeq n φ (m.val + 1) : ℕ) : ℝ) *
      c (φ (Fin.castLE hle m))) = ∑ x ∈ Finset.univ.map emb,
      ((gSeq n φ x.val - gSeq n φ (x.val + 1) : ℕ) : ℝ) * c (φ x) by rw [Finset.sum_map]; rfl]
  symm; refine Finset.sum_subset (Finset.subset_univ _) fun m _ hm ↦ ?_
  have hge : blgStopIndex n φ ≤ m.val := by
    by_contra! hlt; exact hm (Finset.mem_map.mpr ⟨⟨m.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
  rw [gSeq_eq_one_of_blgStopIndex_le hn φ hge, gSeq_eq_one_of_blgStopIndex_le hn φ (by omega)]; simp

/-- Lower bound for minimum-cost Hamiltonian paths on circulant instances: for `2 ≤ n`, any cost
permutation `IsCostPerm c φ`, and any Hamiltonian path `p` on `K_n`, the cost of `p` is at least
`∑ m : Fin (blgStopIndex n φ), (gSeq n φ m - gSeq n φ (m + 1)) * c (φ m)`. -/
theorem blg_cost_le_of_isHamiltonian {n : ℕ} (hn : 2 ≤ n) {c : Fin (n / 2) → ℝ}
    {φ : Equiv.Perm (Fin (n / 2))} (hc : IsCostPerm c φ) {u v : Fin n}
    {p : (⊤ : SimpleGraph (Fin n)).Walk u v} (hp : p.IsHamiltonian) :
    (∑ m : Fin (blgStopIndex n φ), ((gSeq n φ m.val - gSeq n φ (m.val + 1) : ℕ) : ℝ) *
      c (φ (Fin.castLE (blgStopIndex_le_half hn φ) m))) ≤
      ∑ i : Fin (n / 2), (p.edgeLengthVec i : ℝ) * c i := by
  rw [← sum_blgEdgeVec_mul_cost hn c φ]
  have hmono : Monotone (c ∘ φ) := isCostPerm_iff.mp hc
  let S : ℕ → ℝ := fun k ↦
    ((n - gSeq n φ k : ℕ) : ℝ) - ∑ i ∈ prefixLengthSet n φ k, (p.edgeLengthVec i : ℝ)
  let W : ℕ → ℝ := fun m ↦ if hm : m < n / 2 then c (φ ⟨m, hm⟩) else 0
  have hS_nonneg : ∀ k : ℕ, 0 ≤ S k := fun k ↦ by
    dsimp [S]; rw [← Nat.cast_sum, sub_nonneg]
    exact_mod_cast sum_prefixLengthSet_edgeLengthVec_le (by omega) φ k hp
  have hS_end : S (n / 2) = 0 := by
    dsimp [S]; rw [gSeq_half_eq_one hn φ, prefixLengthSet_of_half_le φ le_rfl, ← Nat.cast_sum,
      p.sum_edgeLengthVec_eq_length, show p.length = n - 1 by simpa using hp.length_eq, sub_self]
  have hS_step : ∀ {m : ℕ} (hm : m < n / 2), S (m + 1) - S m =
      ((gSeq n φ m - gSeq n φ (m + 1) : ℕ) : ℝ) - (p.edgeLengthVec (φ ⟨m, hm⟩) : ℝ) := by
    intro m hm; dsimp [S]
    rw [prefixLengthSet_succ_of_lt φ hm, Finset.sum_insert (by simp [mem_prefixLengthSet_iff])]
    have h1 : gSeq n φ (m + 1) ≤ gSeq n φ m := gSeq_antitone n φ (Nat.le_succ m)
    have h2 : gSeq n φ m ≤ n := by simpa using gSeq_antitone n φ (Nat.zero_le m)
    have h3 : gSeq n φ (m + 1) ≤ n := h1.trans h2
    rw [show n - gSeq n φ (m + 1) = (n - gSeq n φ m) + (gSeq n φ m - gSeq n φ (m + 1)) by
      omega, Nat.cast_add]; ring
  have habel := abel_sum_identity S W (n / 2 - 1)
  rw [show n / 2 - 1 + 1 = n / 2 by omega, hS_end, show S 0 = 0 by simp [S],
    zero_mul, zero_mul, sub_self] at habel
  have htail : 0 ≤ ∑ m ∈ Finset.range (n / 2 - 1), S (m + 1) * (W (m + 1) - W m) :=
    Finset.sum_nonneg fun m hm ↦ mul_nonneg (hS_nonneg _) (by
      rw [Finset.mem_range] at hm
      simp only [W, show m + 1 < n / 2 by omega, show m < n / 2 by omega, ↓reduceDIte, sub_nonneg]
      exact hmono (Nat.le_succ m))
  have hdiff : (∑ m ∈ Finset.range (n / 2), (S (m + 1) - S m) * W m) =
      (∑ i : Fin (n / 2), (blgEdgeVec n φ i : ℝ) * c i) -
        ∑ i : Fin (n / 2), (p.edgeLengthVec i : ℝ) * c i := by
    rw [← Equiv.sum_comp φ (fun i ↦ (blgEdgeVec n φ i : ℝ) * c i),
      ← Equiv.sum_comp φ (fun i ↦ (p.edgeLengthVec i : ℝ) * c i), ← Finset.sum_sub_distrib]
    exact (Finset.sum_bij (fun (m : Fin (n / 2)) _ ↦ m.val)
      (fun m _ ↦ Finset.mem_range.mpr m.isLt) (fun _ _ _ _ h ↦ Fin.ext h)
      (fun m hm ↦ ⟨⟨m, Finset.mem_range.mp hm⟩, Finset.mem_univ _, rfl⟩) fun m _ ↦ by
      simp only [W, m.isLt, ↓reduceDIte, hS_step m.isLt, blgEdgeVec_apply_perm, sub_mul]).symm
  linarith

end BLGLowerBound

section BLGConstructionAndCycleExtension

private abbrev addRightTopHom {n : ℕ} (δ : Fin n) :
    (⊤ : SimpleGraph (Fin n)) →g (⊤ : SimpleGraph (Fin n)) where
  toFun x := x + δ
  map_rel' h := by simpa using h

private lemma edgeLengthCount_map_addRightTopHom {n : ℕ} (δ : Fin n) {u v : Fin n}
    (p : (⊤ : SimpleGraph (Fin n)).Walk u v) (L : ℕ) :
    (p.map (addRightTopHom δ)).edgeLengthCount L = p.edgeLengthCount L := by
  induction p with
  | nil => simp [Walk.edgeLengthCount_nil]
  | cons _ _ ih =>
    rw [Walk.map_cons, Walk.edgeLengthCount_cons, Walk.edgeLengthCount_cons, ih]; simp

private def snakeEnd {n : ℕ} [NeZero n] (a b δ : Fin n) : ℕ → Fin n
  | 0 => b
  | k + 1 => snakeEnd b a δ k + δ

private def snakeWalk {n : ℕ} [NeZero n] {a b : Fin n}
    (P : (⊤ : SimpleGraph (Fin n)).Walk a b) (δ : Fin n) (hδ : δ ≠ 0) :
    ∀ k : ℕ, (⊤ : SimpleGraph (Fin n)).Walk a (snakeEnd a b δ k)
  | 0 => P
  | k + 1 =>
    have hadj : (⊤ : SimpleGraph (Fin n)).Adj b (b + δ) := fun h ↦ hδ (by simpa using h.symm)
    P.append (Walk.cons hadj ((snakeWalk P.reverse δ hδ k).map (addRightTopHom δ)))

private lemma mem_support_snakeWalk_iff {n : ℕ} [NeZero n] (δ : Fin n) (hδ : δ ≠ 0)
    (k : ℕ) {a b : Fin n} (P : (⊤ : SimpleGraph (Fin n)).Walk a b) (v : Fin n) :
    v ∈ (snakeWalk P δ hδ k).support ↔ ∃ t < k + 1, ∃ u ∈ P.support, v = u + t • δ := by
  induction k generalizing a b v with
  | zero =>
    dsimp only [snakeWalk, snakeEnd]
    refine ⟨fun hv ↦ ⟨0, Nat.one_pos, v, hv, by simp⟩, fun ⟨t, ht, u, hu, hvu⟩ ↦ ?_⟩
    obtain rfl : t = 0 := by omega
    simpa [hvu] using hu
  | succ k ih =>
    dsimp only [snakeWalk, snakeEnd]
    rw [Walk.mem_support_append_iff, Walk.support_cons, List.mem_cons, Walk.support_map,
      List.mem_map]
    refine ⟨?_, ?_⟩
    · rintro (hv | hvb | ⟨w, hw, rfl⟩)
      · exact ⟨0, by omega, v, hv, by simp⟩
      · exact ⟨0, by omega, b, Walk.end_mem_support P, by simp [hvb]⟩
      · obtain ⟨t, ht, u, hu, rfl⟩ := (ih P.reverse w).mp hw
        rw [Walk.support_reverse, List.mem_reverse] at hu
        exact ⟨t + 1, by omega, u, hu, by simp [addRightTopHom, succ_nsmul, add_assoc]⟩
    · rintro ⟨_ | t, ht, u, hu, rfl⟩
      · left; simpa using hu
      · refine Or.inr (Or.inr ⟨u + t • δ, (ih P.reverse _).mpr ⟨t, by omega, u, ?_, rfl⟩,
          by simp [addRightTopHom, succ_nsmul, add_assoc]⟩)
        rwa [Walk.support_reverse, List.mem_reverse]

private lemma snakeWalk_isPath {n : ℕ} [NeZero n] (δ : Fin n) (hδ : δ ≠ 0) (k : ℕ)
    {a b : Fin n} (P : (⊤ : SimpleGraph (Fin n)).Walk a b) (hP : P.IsPath)
    (hdisj : ∀ u₁ ∈ P.support, ∀ u₂ ∈ P.support, ∀ t₁ < k + 1, ∀ t₂ < k + 1,
      u₁ + t₁ • δ = u₂ + t₂ • δ → t₁ = t₂) : (snakeWalk P δ hδ k).IsPath := by
  induction k generalizing a b with
  | zero => exact hP
  | succ k ih =>
    rw [Walk.isPath_def]; dsimp only [snakeWalk, snakeEnd]
    rw [Walk.support_append, Walk.support_cons, List.tail_cons, Walk.support_map, List.nodup_append]
    have hih : (snakeWalk P.reverse δ hδ k).IsPath :=
      ih P.reverse hP.reverse fun u₁ hu₁ u₂ hu₂ t₁ ht₁ t₂ ht₂ heq ↦ by
        rw [Walk.support_reverse, List.mem_reverse] at hu₁ hu₂
        have := hdisj u₁ hu₁ u₂ hu₂ (t₁ + 1) (by omega) (t₂ + 1) (by omega)
          (by simpa [succ_nsmul, add_assoc] using congrArg (· + δ) heq); omega
    refine ⟨hP.support_nodup, hih.support_nodup.map (fun _ _ h ↦ add_right_cancel h), ?_⟩
    intro v hvP v' hvR heq; subst heq; obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hvR
    obtain ⟨t, _, u₂, hu₂, rfl⟩ := (mem_support_snakeWalk_iff δ hδ k P.reverse w).mp hw
    rw [Walk.support_reverse, List.mem_reverse] at hu₂
    have := hdisj _ hvP u₂ hu₂ 0 (by omega) (t + 1) (by omega)
      (by simp [succ_nsmul, add_assoc]); omega

private lemma snakeWalk_edgeLengthCount {n : ℕ} [NeZero n] (δ : Fin n) (hδ : δ ≠ 0) (k : ℕ)
    {a b : Fin n} (P : (⊤ : SimpleGraph (Fin n)).Walk a b) (L : ℕ) :
    (snakeWalk P δ hδ k).edgeLengthCount L =
      (k + 1) * P.edgeLengthCount L + k * (if cycleDist n 0 δ = L then 1 else 0) := by
  induction k generalizing a b with
  | zero => dsimp only [snakeWalk, snakeEnd]; simp
  | succ k ih =>
    dsimp only [snakeWalk, snakeEnd]
    rw [Walk.edgeLengthCount_append, Walk.edgeLengthCount_cons, edgeLengthCount_map_addRightTopHom,
      show cycleDist n b (b + δ) = cycleDist n 0 δ by
        simpa [add_comm] using cycleDist_add_right 0 δ b,
      ih P.reverse, Walk.edgeLengthCount_reverse]; ring

/-- Terminal vertex of the recursive BLG coset path at stage `j`. -/
def blgCosetEnd (n : ℕ) (hn : 2 ≤ n) (φ : Equiv.Perm (Fin (n / 2))) : ℕ → Fin n
  | 0 => ⟨0, by omega⟩
  | j + 1 =>
    have : NeZero n := ⟨by omega⟩
    if hj : j < n / 2 then snakeEnd 0 (blgCosetEnd n hn φ j) ⟨(φ ⟨j, hj⟩).val + 1, by omega⟩
      (gSeq n φ j / gSeq n φ (j + 1) - 1) else blgCosetEnd n hn φ j

/-- Recursive copy-and-translate BLG walk on `{v : Fin n | v.val % gSeq n φ j = 0}`, starting at
`⟨0, _⟩ : Fin n` and ending at `blgCosetEnd n hn φ j`. -/
def blgCosetWalk (n : ℕ) (hn : 2 ≤ n) (φ : Equiv.Perm (Fin (n / 2))) :
    ∀ j : ℕ, (⊤ : SimpleGraph (Fin n)).Walk ⟨0, by omega⟩ (blgCosetEnd n hn φ j)
  | 0 => Walk.nil
  | j + 1 =>
    have : NeZero n := ⟨by omega⟩
    if hj : j < n / 2 then
      have hδ : (⟨(φ ⟨j, hj⟩).val + 1, by omega⟩ : Fin n) ≠ 0 := fun h ↦ by
        have := congrArg Fin.val h; simp at this
      (snakeWalk (blgCosetWalk n hn φ j) ⟨(φ ⟨j, hj⟩).val + 1, by omega⟩ hδ
        (gSeq n φ j / gSeq n φ (j + 1) - 1)).copy rfl (by simp [blgCosetEnd, hj])
    else (blgCosetWalk n hn φ j).copy rfl (by simp [blgCosetEnd, hj])

private lemma snakeEnd_zero_zero {n : ℕ} [NeZero n] (δ : Fin n) :
    ∀ k : ℕ, snakeEnd (0 : Fin n) 0 δ k = k • δ
  | 0 => by simp [snakeEnd]
  | k + 1 => by simp [snakeEnd, snakeEnd_zero_zero δ k, succ_nsmul]

@[simp]
theorem blgCosetEnd_zero (n : ℕ) (hn : 2 ≤ n) (φ : Equiv.Perm (Fin (n / 2))) :
    blgCosetEnd n hn φ 0 = ⟨0, by omega⟩ := by rfl

/-- Explicit formula for `blgCosetEnd n hn φ 1` when `2 ≤ n`. -/
theorem blgCosetEnd_one {n : ℕ} [NeZero n] (hn : 2 ≤ n) (φ : Equiv.Perm (Fin (n / 2))) :
    blgCosetEnd n hn φ 1 =
      (n / gSeq n φ 1 - 1) • (⟨(φ ⟨0, Nat.div_pos hn two_pos⟩).val + 1, by
        have := (φ ⟨0, Nat.div_pos hn two_pos⟩).isLt; omega⟩ : Fin n) := by
  have h0 : 0 < n / 2 := Nat.div_pos hn two_pos
  simp only [blgCosetEnd, h0, ↓reduceDIte, gSeq_zero]
  change snakeEnd (0 : Fin n) 0 _ _ = _
  rw [snakeEnd_zero_zero]

private lemma val_add_nsmul {n : ℕ} [NeZero n] (u δ : Fin n) (t : ℕ) :
    (u + t • δ).val = (u.val + t * δ.val) % n := by
  induction t with
  | zero => simp [Nat.mod_eq_of_lt u.isLt]
  | succ t ih => rw [succ_nsmul, ← add_assoc, Fin.val_add, ih, Nat.mod_add_mod]; congr 1; ring

private lemma mul_div_gSeq_cancel {a b c : ℕ} (hc : 0 < c) (hcb : c ∣ b) (hba : b ∣ a) :
    (b / c) * (a / b) = a / c :=
  Nat.eq_of_mul_eq_mul_right hc <| by
    rw [show (b / c) * (a / b) * c = (a / b) * (b / c * c) by ring, Nat.div_mul_cancel hcb,
      Nat.div_mul_cancel hba, Nat.div_mul_cancel (hcb.trans hba)]

/-- At every stage `j`, `blgCosetWalk n hn φ j` visits `{v | v.val % gSeq n φ j = 0}` without
duplicates and uses `gSeq n φ m / gSeq n φ j - gSeq n φ (m + 1) / gSeq n φ j` edges of length
`φ m` for `m.val < j` (`0` otherwise). -/
theorem blgCosetWalk_spec {n : ℕ} (hn : 2 ≤ n) (φ : Equiv.Perm (Fin (n / 2))) (j : ℕ) :
    (∀ v : Fin n, v ∈ (blgCosetWalk n hn φ j).support ↔ v.val % gSeq n φ j = 0) ∧
    (blgCosetWalk n hn φ j).IsPath ∧
    (∀ m : Fin (n / 2), (blgCosetWalk n hn φ j).edgeLengthCount ((φ m).val + 1) =
      if m.val < j then
        gSeq n φ m.val / gSeq n φ j - gSeq n φ (m.val + 1) / gSeq n φ j
      else 0) := by
  have : NeZero n := ⟨by omega⟩
  induction j with
  | zero =>
    dsimp only [blgCosetWalk, blgCosetEnd]
    refine ⟨fun v ↦ ?_, Walk.IsPath.nil, fun _ ↦ by simp⟩
    rw [Walk.support_nil, List.mem_singleton, gSeq_zero, Nat.mod_eq_of_lt v.isLt, Fin.ext_iff]
  | succ j ih =>
    obtain ⟨ih_mem, ih_path, ih_cnt⟩ := ih; dsimp only [blgCosetWalk]
    by_cases hj : j < n / 2
    · simp only [hj, ↓reduceDIte, Walk.support_copy, Walk.isPath_copy, Walk.edgeLengthCount_copy]
      set s := (φ ⟨j, hj⟩).val + 1
      let δ : Fin n := ⟨s, by omega⟩
      have hδ : δ ≠ 0 := fun h ↦ by have := congrArg Fin.val h; simp [δ, s] at this
      set q := gSeq n φ j / gSeq n φ (j + 1)
      have hq1 : 1 ≤ q :=
        Nat.div_pos (gSeq_antitone n φ (Nat.le_succ j)) (gSeq_pos (by omega) φ (j + 1))
      have hg_pos : 0 < gSeq n φ j := gSeq_pos (by omega) φ j
      have hgcd : Nat.gcd (gSeq n φ j) s = gSeq n φ (j + 1) := by
        rw [gSeq_succ_of_lt φ hj, Nat.gcd_comm]
      refine ⟨fun v ↦ ?_, ?_, fun m ↦ ?_⟩
      · rw [mem_support_snakeWalk_iff δ hδ (q - 1), show q - 1 + 1 = q by omega]
        refine ⟨?_, fun hv ↦ ?_⟩
        · rintro ⟨t, _, u, hu, rfl⟩
          have hu_dvd := (gSeq_dvd_prev n φ j).trans (Nat.dvd_of_mod_eq_zero ((ih_mem u).mp hu))
          have hs_dvd : gSeq n φ (j + 1) ∣ δ.val := by
            dsimp [δ]; rw [gSeq_succ_of_lt φ hj]; exact Nat.gcd_dvd_left s _
          rw [val_add_nsmul u δ t, Nat.mod_mod_of_dvd _ (gSeq_dvd_n n φ (j + 1)), Nat.add_mod,
            Nat.mod_eq_zero_of_dvd hu_dvd, Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hs_dvd t),
            zero_add, Nat.zero_mod]
        · have h0y : (⟨0, hg_pos⟩ : Fin (gSeq n φ j)).val % Nat.gcd (gSeq n φ j) s =
              (⟨v.val % gSeq n φ j, Nat.mod_lt _ hg_pos⟩ : Fin (gSeq n φ j)).val %
                Nat.gcd (gSeq n φ j) s := by
            dsimp; rw [Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_left _ _), hgcd, hv]
          obtain ⟨t, ht, hstep⟩ := exists_stepAdvance_eq_of_mod_gcd_eq h0y
          let u : Fin n := v - t • δ
          have hv_eq : v = u + t • δ := (sub_add_cancel v (t • δ)).symm
          rw [hgcd] at ht
          refine ⟨t, ht, u, (ih_mem u).mpr ?_, hv_eq⟩
          have hts : (t * δ.val) % gSeq n φ j = v.val % gSeq n φ j := by
            rw [stepAdvance_def] at hstep; simpa [δ] using congrArg Fin.val hstep
          have hmeq : u.val + t * δ.val ≡ 0 + t * δ.val [MOD gSeq n φ j] := by
            change (u.val + t * δ.val) % gSeq n φ j = (0 + t * δ.val) % gSeq n φ j
            rw [zero_add, hts, ← Nat.mod_mod_of_dvd _ (gSeq_dvd_n n φ j),
              ← val_add_nsmul u δ t, ← hv_eq]
          simpa [Nat.ModEq] using Nat.ModEq.add_right_cancel' (t * δ.val) hmeq
      · refine snakeWalk_isPath δ hδ (q - 1) _ ih_path ?_
        rw [show q - 1 + 1 = q by omega]
        intro u₁ hu₁ u₂ hu₂ t₁ ht₁ t₂ ht₂ heq
        have hmod : (0 + t₁ * s) % gSeq n φ j = (0 + t₂ * s) % gSeq n φ j := by
          have hval := congrArg (fun x : Fin n ↦ x.val % gSeq n φ j) heq
          have hgd := gSeq_dvd_n n φ j
          rw [val_add_nsmul u₁ δ t₁, val_add_nsmul u₂ δ t₂,
            Nat.mod_mod_of_dvd _ hgd, Nat.mod_mod_of_dvd _ hgd] at hval
          conv_lhs at hval => rw [Nat.add_mod, (ih_mem u₁).mp hu₁, zero_add, Nat.mod_mod]
          conv_rhs at hval => rw [Nat.add_mod, (ih_mem u₂).mp hu₂, zero_add, Nat.mod_mod]
          simpa [δ] using hval
        exact stepAdvance_injOn_range_div_gcd s ⟨0, hg_pos⟩
          (by simpa [Finset.mem_range, hgcd] using ht₁)
          (by simpa [Finset.mem_range, hgcd] using ht₂) (Fin.ext hmod)
      · have h0d : cycleDist n 0 δ = s := cycleDist_zero_fin hn
          (by dsimp [s]; omega) (by dsimp [s]; have := (φ ⟨j, hj⟩).isLt; omega)
        rw [snakeWalk_edgeLengthCount δ hδ (q - 1), show q - 1 + 1 = q by omega, ih_cnt m, h0d]
        have hne_of_ne : m.val ≠ j → s ≠ (φ m).val + 1 := fun hmj hs_eq ↦
          hmj (congrArg Fin.val (φ.injective (Fin.ext (by dsimp [s] at hs_eq; omega) :
            φ ⟨j, hj⟩ = φ m))).symm
        rcases lt_trichotomy m.val j with hlt | heq | hgt
        · simp only [hlt, show m.val < j + 1 by omega, ↓reduceIte, hne_of_ne hlt.ne, mul_zero,
            add_zero, q]
          rw [Nat.mul_sub,
            mul_div_gSeq_cancel (gSeq_pos (by omega) φ (j + 1)) (gSeq_dvd_prev n φ j)
              (gSeq_dvd_of_le n φ hlt.le),
            mul_div_gSeq_cancel (gSeq_pos (by omega) φ (j + 1)) (gSeq_dvd_prev n φ j)
              (gSeq_dvd_of_le n φ hlt)]
        · obtain rfl : m = ⟨j, hj⟩ := Fin.ext heq
          simp only [lt_irrefl, ↓reduceIte, mul_zero, zero_add, s, Nat.lt_succ_self, mul_one, q,
            Nat.div_self (gSeq_pos (by omega) φ (j + 1))]
        · simp [show ¬ m.val < j by omega, show ¬ m.val < j + 1 by omega, hne_of_ne hgt.ne']
    · have hj_ge : n / 2 ≤ j := Nat.not_lt.mp hj
      simp only [hj, ↓reduceDIte, Walk.support_copy, Walk.isPath_copy, Walk.edgeLengthCount_copy,
        gSeq_succ_of_ge φ hj_ge]
      exact ⟨ih_mem, ih_path, fun m ↦ by
        rw [ih_cnt m]; simp [m.isLt.trans_le hj_ge, m.isLt.trans_le (hj_ge.trans (Nat.le_succ j))]⟩

/-- `blgCosetWalk n hn φ j` has `n / gSeq n φ j - 1` edges. -/
theorem blgCosetWalk_length {n : ℕ} (hn : 2 ≤ n) (φ : Equiv.Perm (Fin (n / 2))) (j : ℕ) :
    (blgCosetWalk n hn φ j).length = n / gSeq n φ j - 1 := by
  obtain ⟨hmem, hpath, _⟩ := blgCosetWalk_spec hn φ j
  have hcard : (blgCosetWalk n hn φ j).support.length = n / gSeq n φ j := by
    rw [← List.toFinset_card_of_nodup hpath.support_nodup, show
      (blgCosetWalk n hn φ j).support.toFinset =
        Finset.univ.filter (fun v : Fin n ↦ v.val % gSeq n φ j = 0) by
      ext v; simp [hmem v]]
    exact card_filter_mod_gSeq_eq (by omega) φ (gSeq_pos (by omega) φ j)
  rw [Walk.length_support] at hcard; omega

/-- For `blgStopIndex n φ ≤ j`, `blgCosetWalk n hn φ j` is a Hamiltonian path with
`edgeLengthVec = blgEdgeVec n φ`. -/
theorem blgCosetWalk_isHamiltonian_and_edgeLengthVec {n j : ℕ} (hn : 2 ≤ n)
    (φ : Equiv.Perm (Fin (n / 2))) (hj : blgStopIndex n φ ≤ j) :
    (blgCosetWalk n hn φ j).IsHamiltonian ∧
      (blgCosetWalk n hn φ j).edgeLengthVec = blgEdgeVec n φ := by
  obtain ⟨hmem, hpath, hcnt⟩ := blgCosetWalk_spec hn φ j
  have hg1 : gSeq n φ j = 1 := gSeq_eq_one_of_blgStopIndex_le hn φ hj
  refine ⟨hpath.isHamiltonian_iff.mpr fun v ↦ by rw [hmem, hg1, Nat.mod_one], ?_⟩
  ext i; obtain ⟨m, rfl⟩ := φ.surjective i
  rw [Walk.edgeLengthVec_apply, hcnt m, blgEdgeVec_apply_perm]
  by_cases hlt : m.val < j
  · simp [hlt, hg1]
  · simp only [hlt, ↓reduceIte]
    rw [gSeq_eq_one_of_blgStopIndex_le hn φ (hj.trans (Nat.not_lt.mp hlt)),
      gSeq_eq_one_of_blgStopIndex_le hn φ (by omega)]

/-- Constructive existence of Bach–Luby–Goldwasser Hamiltonian paths: for every `2 ≤ n` and every
permutation `φ : Equiv.Perm (Fin (n / 2))`, there exists a Hamiltonian path `p` on `K_n` with
`p.edgeLengthVec = blgEdgeVec n φ`. -/
theorem exists_blg_hamiltonian_path {n : ℕ} (hn : 2 ≤ n) (φ : Equiv.Perm (Fin (n / 2))) :
    ∃ (u v : Fin n) (p : (⊤ : SimpleGraph (Fin n)).Walk u v),
      p.IsHamiltonian ∧ p.edgeLengthVec = blgEdgeVec n φ :=
  ⟨⟨0, by omega⟩, blgCosetEnd n hn φ (blgStopIndex n φ), blgCosetWalk n hn φ (blgStopIndex n φ),
    blgCosetWalk_isHamiltonian_and_edgeLengthVec hn φ le_rfl⟩

/-- Every BLG edge-length vector `blgEdgeVec n φ` (`2 ≤ n`) is realizable by a Hamiltonian path on
`K_n`. -/
theorem isRealizablePathEdgeLengths_blgEdgeVec {n : ℕ} (hn : 2 ≤ n)
    (φ : Equiv.Perm (Fin (n / 2))) : IsRealizablePathEdgeLengths n (blgEdgeVec n φ) :=
  (isRealizablePathEdgeLengths_iff n (blgEdgeVec n φ)).mpr (exists_blg_hamiltonian_path hn φ)

/-- Bach–Luby–Goldwasser minimum-cost Hamiltonian path theorem on circulant instances: for `2 ≤ n`
and `IsCostPerm c φ`, `blgEdgeVec n φ` is realized by a Hamiltonian path of cost
`∑ m : Fin (blgStopIndex n φ), (gSeq n φ m - gSeq n φ (m + 1)) * c (φ m)`, and every Hamiltonian
path on `K_n` has cost at least this quantity. -/
theorem prop_HP_min_cost {n : ℕ} (hn : 2 ≤ n) {c : Fin (n / 2) → ℝ}
    {φ : Equiv.Perm (Fin (n / 2))} (hc : IsCostPerm c φ) :
    (∃ (u v : Fin n) (p : (⊤ : SimpleGraph (Fin n)).Walk u v),
      p.IsHamiltonian ∧ p.edgeLengthVec = blgEdgeVec n φ ∧
      (∑ i : Fin (n / 2), (p.edgeLengthVec i : ℝ) * c i) =
        ∑ m : Fin (blgStopIndex n φ), ((gSeq n φ m.val - gSeq n φ (m.val + 1) : ℕ) : ℝ) *
          c (φ (Fin.castLE (blgStopIndex_le_half hn φ) m))) ∧
    ∀ (u v : Fin n) (q : (⊤ : SimpleGraph (Fin n)).Walk u v), q.IsHamiltonian →
      (∑ m : Fin (blgStopIndex n φ), ((gSeq n φ m.val - gSeq n φ (m.val + 1) : ℕ) : ℝ) *
        c (φ (Fin.castLE (blgStopIndex_le_half hn φ) m))) ≤
        ∑ i : Fin (n / 2), (q.edgeLengthVec i : ℝ) * c i := by
  obtain ⟨u, v, p, hp, hvec⟩ := exists_blg_hamiltonian_path hn φ
  exact ⟨⟨u, v, p, hp, hvec, by rw [hvec, sum_blgEdgeVec_mul_cost hn c φ]⟩,
    fun _ _ _ hq ↦ blg_cost_le_of_isHamiltonian hn hc hq⟩

private lemma not_mem_edges_of_isPath_of_two_le_length {V : Type*} {G : SimpleGraph V}
    {u v : V} (hne : u ≠ v) {p : G.Walk v u} (hp : p.IsPath) (hlen : 2 ≤ p.length) :
    s(u, v) ∉ p.edges := by
  cases p with
  | nil => simp at hlen
  | @cons _ w _ _ q =>
    obtain ⟨hv_notin, hq_nodup⟩ := List.nodup_cons.mp (by simpa [Walk.isPath_def] using hp)
    simp only [Walk.edges_cons, List.mem_cons]; rintro (heq | hmem)
    · rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact hne rfl
      · cases q with
        | nil => simp at hlen
        | cons _ r => exact (List.nodup_cons.mp hq_nodup).1 (Walk.end_mem_support r)
    · exact hv_notin (Walk.mem_support_of_mem_edges hmem (Sym2.mem_mk_right u v))

/-- Extending a BLG path with final coset index `2` to a Hamiltonian cycle: for `3 ≤ n` and
`φ : Equiv.Perm (Fin (n / 2))`, if `gSeq n φ (blgStopIndex n φ - 1) = 2`, then adding a second
edge of length `iLast := φ (blgStopIndex n φ - 1)` closes `blgCosetWalk` into a Hamiltonian cycle
at `⟨0, _⟩ : Fin n` with `edgeLengthVec = Function.update (blgEdgeVec n φ) iLast 2`. -/
theorem exists_blg_extended_cycle {n : ℕ} (hn : 3 ≤ n) (φ : Equiv.Perm (Fin (n / 2)))
    (hg : gSeq n φ (blgStopIndex n φ - 1) = 2) :
    let iLast : Fin (n / 2) := φ ⟨blgStopIndex n φ - 1,
      (Nat.sub_lt (one_le_blgStopIndex (by omega) φ) Nat.one_pos).trans_le
        (blgStopIndex_le_half (by omega) φ)⟩
    ∃ C : (⊤ : SimpleGraph (Fin n)).Walk ⟨0, by omega⟩ ⟨0, by omega⟩,
      C.IsHamiltonianCycle ∧ C.edgeLengthVec = Function.update (blgEdgeVec n φ) iLast 2 := by
  intro iLast; have : NeZero n := ⟨by omega⟩; have hn2 : 2 ≤ n := by omega
  have hℓ1 := one_le_blgStopIndex hn2 φ; have hℓ_half := blgStopIndex_le_half hn2 φ
  have hj_lt : blgStopIndex n φ - 1 < n / 2 := by omega
  have hj_succ : blgStopIndex n φ - 1 + 1 = blgStopIndex n φ := by omega
  let v0 : Fin n := ⟨0, by omega⟩; let δ : Fin n := ⟨iLast.val + 1, by omega⟩
  have hend : blgCosetEnd n hn2 φ (blgStopIndex n φ) = δ := by
    rw [← hj_succ]; simp only [blgCosetEnd, hj_lt, ↓reduceDIte, hj_succ]
    rw [show gSeq n φ (blgStopIndex n φ - 1) / gSeq n φ (blgStopIndex n φ) - 1 = 1 by
      rw [hg, gSeq_blgStopIndex hn2 φ]]; exact zero_add δ
  let P := (blgCosetWalk n hn2 φ (blgStopIndex n φ)).copy rfl hend
  obtain ⟨hmem_raw, hpath_raw, _⟩ := blgCosetWalk_spec hn2 φ (blgStopIndex n φ)
  obtain ⟨_, hPvec⟩ := blgCosetWalk_isHamiltonian_and_edgeLengthVec hn2 φ le_rfl
  have hPpath : P.IsPath := (Walk.isPath_copy _ _ _).mpr hpath_raw
  have h0δ : v0 ≠ δ := fun h ↦ by have := congrArg Fin.val h; simp [v0, δ] at this
  refine ⟨Walk.cons h0δ P.reverse, ?_, ?_⟩
  · rw [Walk.isHamiltonianCycle_iff_isCycle_and_forall_mem_support]
    refine ⟨(Walk.cons_isCycle_iff P.reverse h0δ).mpr ⟨hPpath.reverse, ?_⟩, fun v ↦ ?_⟩
    · refine not_mem_edges_of_isPath_of_two_le_length h0δ hPpath.reverse ?_
      dsimp only [P]; rw [Walk.length_reverse, Walk.length_copy, blgCosetWalk_length hn2 φ,
        gSeq_blgStopIndex hn2 φ, Nat.div_one]; omega
    · rw [Walk.support_cons, List.mem_cons, Walk.support_reverse, List.mem_reverse]; right
      dsimp only [P]; rw [Walk.support_copy, hmem_raw, gSeq_blgStopIndex hn2 φ, Nat.mod_one]
  · ext i; dsimp only [P]
    have h0d : cycleDist n v0 δ = iLast.val + 1 :=
      cycleDist_zero_fin hn2 (by omega) (by have := iLast.isLt; omega)
    rw [Walk.edgeLengthVec_apply, Walk.edgeLengthCount_cons, Walk.edgeLengthCount_reverse,
      Walk.edgeLengthCount_copy, ← Walk.edgeLengthVec_apply, congrFun hPvec i, h0d]
    by_cases hi : i = iLast
    · subst hi; rw [Function.update_self]; dsimp only [iLast]
      rw [blgEdgeVec_apply_perm, hg, hj_succ, gSeq_blgStopIndex hn2 φ]; simp
    · rw [Function.update_of_ne hi,
        ite_eq_right_iff.mpr (fun h ↦ absurd (Fin.ext (by omega)).symm hi), zero_add]

end BLGConstructionAndCycleExtension

end Papers.arxiv_2506_10758
