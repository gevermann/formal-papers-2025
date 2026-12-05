module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Péter L. Erdős, Gábor Lippner, Na'ama Nevo, and Lajos Soukup, "Any fully graphic region of degree
sequences can be sampled rapidly", arXiv:2511.13564 (v1), https://arxiv.org/abs/2511.13564v1.
Original paper copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2511_13564/README.md. -/

public import Papers.arxiv_2511_13564.HalfGraph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Balanced Bipartite Realizations and Split-Half-Graph Rigidity

Formalizes balanced bipartite graph existence with prescribed edge count and degree bounds
(Lemma 3.2) and the split-half-graph Tyshkevich construction with realization rigidity and
perturbation-quotient monotonicity from Section 3.1 of Péter L. Erdős, Gábor Lippner, Na'ama Nevo,
and Lajos Soukup, *Any fully graphic region of degree sequences can be sampled rapidly*
(`arXiv:2511.13564v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2511_13564.exists_bipartite_degree_bounds`: balanced bipartite graph existence
  with prescribed edge count and row/column degree bounds.
* `Papers.arxiv_2511_13564.splitHalfGraph`, `Papers.arxiv_2511_13564.splitHalfGraph_adj`:
  split-half-graph construction partitioning `Fin n` into clique `X`, half-graph `R`, and
  independent set `Y`.
* `Papers.arxiv_2511_13564.partialPPStrict_halfGraphSeq_le_splitHalfGraph`,
  `Papers.arxiv_2511_13564.exists_splitHalfGraph_in_simpleRegion`: Tyshkevich realization
  rigidity, monotonicity $\partial^{++}_{\mathrm{strict}}(\mathbf{h}_k) \le
  \partial^{++}_{\mathrm{strict}}(D)$, and membership in `simpleRegion`.

## Source correspondence

`p-stable-final.tex` (`arXiv:2511.13564v1`, Section 3.1,
lines 1289–1312):
* Split-half-graph partition $X \uplus Y \uplus R$ and boundary monotonicity (lines 1289–1301):
  `splitHalfGraph`, `partialPPStrict_halfGraphSeq_le_splitHalfGraph`,
  `exists_splitHalfGraph_in_simpleRegion`.
* Balanced bipartite realization lemma (`\label{eq:a_cons}`, lines 1302–1312):
  `exists_bipartite_degree_bounds`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_13564

open Finset SimpleGraph

/-! ### Balanced bipartite realization with bounded degrees -/

section BalancedBipartite

private lemma not_mod_eq_of_lt {t₁ t₂ y : ℕ} (hlt : t₁ < t₂) (hlen : t₂ - t₁ < y)
    (hmod : t₁ % y = t₂ % y) : False := by
  have h1 : y * (t₁ / y) + t₁ % y = t₁ := Nat.div_add_mod t₁ y
  have h2 : y * (t₂ / y) + t₂ % y = t₂ := Nat.div_add_mod t₂ y
  have hq : t₁ / y < t₂ / y := by
    by_contra hqge
    have : y * (t₂ / y) ≤ y * (t₁ / y) := Nat.mul_le_mul_left y (by omega)
    omega
  have hm : y * (t₁ / y + 1) ≤ y * (t₂ / y) := Nat.mul_le_mul_left y hq
  rw [mul_add, mul_one] at hm; omega

private lemma injOn_mod_Ico {a b y : ℕ} (hlen : b - a ≤ y) :
    Set.InjOn (· % y) (Finset.Ico a b : Set ℕ) := by
  intro t₁ ht₁ t₂ ht₂ hmod
  simp only [Finset.coe_Ico, Set.mem_Ico] at ht₁ ht₂
  dsimp only at hmod
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact not_mod_eq_of_lt hlt (by omega) hmod
  · exact not_mod_eq_of_lt hgt (by omega) hmod.symm

/-- Balanced bipartite realization: for `1 ≤ x`, `c₁ < x + y + r`, `x + r ≤ c₁ + 1`, and any
edge count `e` with `c₂ * y ≤ e ≤ x * (c₁ + 1 - (x + r))`, there exists a decidable bipartite
relation `B : Fin x → Fin y → Prop` of size `e` whose row degrees lie in
`[e / x, c₁ + 1 - (x + r)]` and whose column degrees lie in `[c₂, x]`. -/
theorem exists_bipartite_degree_bounds {x y c₁ c₂ r e : ℕ}
    (hx : 1 ≤ x) (hc₁ : c₁ < x + y + r) (hx_hi : x + r ≤ c₁ + 1)
    (he_lo : c₂ * y ≤ e) (he_hi : e ≤ x * (c₁ + 1 - (x + r))) :
    ∃ (B : Fin x → Fin y → Prop) (_ : DecidableRel B),
      #(Finset.univ.filter fun p : Fin x × Fin y ↦ B p.1 p.2) = e ∧
      (∀ i : Fin x, e / x ≤ #(Finset.univ.filter (B i)) ∧
        #(Finset.univ.filter (B i)) ≤ c₁ + 1 - (x + r)) ∧
      (∀ j : Fin y, c₂ ≤ #(Finset.univ.filter (B · j)) ∧
        #(Finset.univ.filter (B · j)) ≤ x) := by
  rcases Nat.eq_zero_or_pos y with rfl | hy
  · have he0 : e = 0 := by
      have : c₁ + 1 - (x + r) = 0 := by omega
      rw [this, mul_zero] at he_hi; omega
    subst he0
    exact ⟨fun _ _ ↦ False, inferInstance, by simp, fun _ ↦ by simp [Nat.zero_div],
      fun j ↦ Fin.elim0 j⟩
  · let M := c₁ + 1 - (x + r)
    have hMy : M ≤ y := by omega
    let S : ℕ → ℕ := fun a ↦ a * (e / x) + min a (e % x)
    have hS_step : ∀ a : ℕ, S (a + 1) = S a + (e / x + if a < e % x then 1 else 0) := fun a ↦ by
      dsimp [S]; rw [add_one_mul]; split_ifs <;> omega
    have hS_mono : Monotone S :=
      monotone_nat_of_le_succ fun a ↦ by rw [hS_step]; exact Nat.le_add_right _ _
    have hSx : S x = e := by
      dsimp [S]; rw [min_eq_right (Nat.mod_lt e hx).le, Nat.div_add_mod]
    let B : Fin x → Fin y → Prop := fun i j ↦
      ∃ t ∈ Finset.Ico (S i.1) (S (i.1 + 1)), t % y = j.1
    let instDec : DecidableRel B := fun _ _ ↦ by dsimp [B]; infer_instance
    have hrow_len_le : ∀ i : Fin x, S (i.1 + 1) - S i.1 ≤ M := fun i ↦ by
      rw [hS_step]
      split_ifs with hlt
      · have hdiv_lt : e / x < M := by
          by_contra hge
          have h1 : x * M ≤ x * (e / x) := Nat.mul_le_mul_left x (by omega)
          have h2 : x * (e / x) + e % x = e := Nat.div_add_mod e x
          have h3 : x * M = x * (c₁ + 1 - (x + r)) := rfl
          omega
        omega
      · have hdiv_le : e / x ≤ M :=
          (Nat.div_le_div_right he_hi).trans (by rw [Nat.mul_div_cancel_left _ hx])
        omega
    have hrow_card : ∀ i : Fin x, #(Finset.univ.filter (B i)) = S (i.1 + 1) - S i.1 := fun i ↦ by
      let φ : ℕ → Fin y := fun t ↦ ⟨t % y, Nat.mod_lt t hy⟩
      have himg : Finset.univ.filter (B i) = (Finset.Ico (S i.1) (S (i.1 + 1))).image φ := by
        ext j; simp only [B, φ, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨fun ⟨t, ht, htj⟩ ↦ ⟨t, ht, Fin.ext htj⟩,
          fun ⟨t, ht, htj⟩ ↦ ⟨t, ht, congrArg Fin.val htj⟩⟩
      have hinj : Set.InjOn φ (Finset.Ico (S i.1) (S (i.1 + 1)) : Set ℕ) := fun t₁ ht₁ t₂ ht₂ hφ ↦
        injOn_mod_Ico ((hrow_len_le i).trans hMy) ht₁ ht₂ (congrArg Fin.val hφ)
      rw [himg, Finset.card_image_of_injOn hinj, Nat.card_Ico]
    have hdisj : Pairwise fun i i' : Fin x ↦
        Disjoint (Finset.Ico (S i.1) (S (i.1 + 1))) (Finset.Ico (S i'.1) (S (i'.1 + 1))) := by
      intro i i' hne; rw [Finset.disjoint_left]; intro t ht₁ ht₂
      rw [Finset.mem_Ico] at ht₁ ht₂
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have hle : S (i.1 + 1) ≤ S i'.1 := hS_mono hlt; omega
      · have hle : S (i'.1 + 1) ≤ S i.1 := hS_mono hgt; omega
    have hsum_rows : ∑ i : Fin x, (S (i.1 + 1) - S i.1) = e := by
      have htel : ∀ n : ℕ, ∑ a ∈ Finset.range n, (S (a + 1) - S a) = S n := fun n ↦ by
        induction n with
        | zero => simp [S]
        | succ n ih =>
          rw [Finset.sum_range_succ, ih]
          have hle : S n ≤ S (n + 1) := hS_mono (Nat.le_succ n); omega
      rw [Fin.sum_univ_eq_sum_range (fun a ↦ S (a + 1) - S a) x, htel x, hSx]
    have hbiU : Finset.univ.biUnion (fun i : Fin x ↦ Finset.Ico (S i.1) (S (i.1 + 1))) =
        Finset.range e := by
      refine Finset.eq_of_subset_of_card_le (fun t ht ↦ ?_) ?_
      · rcases Finset.mem_biUnion.mp ht with ⟨i, _, hti⟩
        rw [Finset.mem_Ico] at hti; rw [Finset.mem_range]
        have hle : S (i.1 + 1) ≤ S x := hS_mono i.2
        rw [hSx] at hle; omega
      · rw [Finset.card_range, Finset.card_biUnion fun i _ i' _ hne ↦ hdisj hne]
        simp_rw [Nat.card_Ico, hsum_rows]; exact le_rfl
    refine ⟨B, instDec, ?_, fun i ↦ ⟨by rw [hrow_card i, hS_step]; omega,
      by rw [hrow_card i]; exact hrow_len_le i⟩, fun j ↦ ?_⟩
    · rw [show #(Finset.univ.filter fun p : Fin x × Fin y ↦ B p.1 p.2) =
          ∑ i : Fin x, #(Finset.univ.filter (B i)) by
        simp only [Finset.card_filter]; exact Fintype.sum_prod_type _,
        Finset.sum_congr rfl fun i _ ↦ hrow_card i, hsum_rows]
    · refine ⟨?_, (Finset.card_filter_le _ _).trans (by simp)⟩
      have hcol_eq : #(Finset.univ.filter (B · j)) =
          #((Finset.range e).filter fun t ↦ t % y = j.1) := by
        have hper_i : ∀ i : Fin x, (if B i j then 1 else 0) =
            #((Finset.Ico (S i.1) (S (i.1 + 1))).filter fun t ↦ t % y = j.1) := fun i ↦ by
          by_cases hBij : B i j
          · rw [ite_eq_left_iff.mpr fun h ↦ (h hBij).elim]
            rcases hBij with ⟨t₀, ht₀, hmod₀⟩
            rw [show ((Finset.Ico (S i.1) (S (i.1 + 1))).filter fun t ↦ t % y = j.1) = {t₀} by
              ext t; simp only [Finset.mem_filter, Finset.mem_singleton]
              exact ⟨fun ⟨ht, hm⟩ ↦ injOn_mod_Ico ((hrow_len_le i).trans hMy) ht ht₀
                (hm.trans hmod₀.symm), fun h ↦ h ▸ ⟨ht₀, hmod₀⟩⟩, Finset.card_singleton]
          · rw [ite_eq_right_iff.mpr fun h ↦ (hBij h).elim, eq_comm, Finset.card_eq_zero,
              Finset.eq_empty_iff_forall_notMem]
            exact fun t ht ↦ hBij ⟨t, (Finset.mem_filter.mp ht).1, (Finset.mem_filter.mp ht).2⟩
        rw [Finset.card_filter, Finset.sum_congr rfl fun i _ ↦ hper_i i, ← hbiU,
          Finset.filter_biUnion, Finset.card_biUnion]
        exact fun i _ i' _ hne ↦ (hdisj hne).mono (Finset.filter_subset _ _)
          (Finset.filter_subset _ _)
      rw [hcol_eq]
      have hj_lt := j.2
      have := Finset.card_le_card_of_injOn (fun q : ℕ ↦ q * y + j.1)
        (s := Finset.range c₂) (t := (Finset.range e).filter fun t ↦ t % y = j.1)
        (fun q hq ↦ by
          rw [Finset.mem_coe, Finset.mem_range] at hq
          rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
          refine ⟨?_, by rw [Nat.mul_add_mod', Nat.mod_eq_of_lt hj_lt]⟩
          have hmul : (q + 1) * y ≤ c₂ * y := Nat.mul_le_mul_right y hq
          calc q * y + j.1 < q * y + y := Nat.add_lt_add_left hj_lt _
            _ = (q + 1) * y := by ring
            _ ≤ e := hmul.trans he_lo)
        (fun q₁ _ q₂ _ h ↦ Nat.eq_of_mul_eq_mul_right hy (Nat.add_right_cancel h))
      simpa using this

end BalancedBipartite

/-! ### Split-half-graph realizations and perturbation-quotient monotonicity -/

section SplitHalfGraph

/-- Split-half-graph on `Fin n` with clique part `X = {u | u.1 < x}`, middle part
`R = {u | x ≤ u.1 ∧ u.1 < x + 2 * k}` inducing `halfGraph k`, independent part
`Y = {u | x + 2 * k ≤ u.1}`, complete cross-edges on `X × R`, no cross-edges on `Y × R`, and
bipartite adjacency `B` on `X × Y`. -/
def splitHalfGraph {n k x : ℕ} (B : Fin x → Fin (n - x - 2 * k) → Prop) :
    SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ (
    (u.1 < x ∧ v.1 < x + 2 * k) ∨ (v.1 < x ∧ u.1 < x + 2 * k) ∨
    (x ≤ u.1 ∧ u.1 < x + 2 * k ∧ x ≤ v.1 ∧ v.1 < x + 2 * k ∧ 2 * x + 2 * k ≤ u.1 + v.1 + 1) ∨
    (∃ (hu : u.1 < x) (hv : x + 2 * k ≤ v.1), B ⟨u.1, hu⟩ ⟨v.1 - x - 2 * k, by omega⟩) ∨
    (∃ (hv : v.1 < x) (hu : x + 2 * k ≤ u.1), B ⟨v.1, hv⟩ ⟨u.1 - x - 2 * k, by omega⟩))
  symm := ⟨fun u v ⟨hne, h⟩ ↦ ⟨hne.symm, by
    rcases h with h1 | h2 | h3 | h4 | h5
    · exact Or.inr (Or.inl h1)
    · exact Or.inl h2
    · exact Or.inr (Or.inr (Or.inl ⟨h3.2.2.1, h3.2.2.2.1, h3.1, h3.2.1, by omega⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h4)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h5)))⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Adjacency characterization for `splitHalfGraph B`. -/
@[simp, grind =]
theorem splitHalfGraph_adj {n k x : ℕ} (B : Fin x → Fin (n - x - 2 * k) → Prop) (u v : Fin n) :
    (splitHalfGraph B).Adj u v ↔ u ≠ v ∧ (
      (u.1 < x ∧ v.1 < x + 2 * k) ∨ (v.1 < x ∧ u.1 < x + 2 * k) ∨
      (x ≤ u.1 ∧ u.1 < x + 2 * k ∧ x ≤ v.1 ∧ v.1 < x + 2 * k ∧ 2 * x + 2 * k ≤ u.1 + v.1 + 1) ∨
      (∃ (hu : u.1 < x) (hv : x + 2 * k ≤ v.1), B ⟨u.1, hu⟩ ⟨v.1 - x - 2 * k, by omega⟩) ∨
      (∃ (hv : v.1 < x) (hu : x + 2 * k ≤ u.1), B ⟨v.1, hv⟩ ⟨u.1 - x - 2 * k, by omega⟩)) := by
  rfl

private def embR {n k x : ℕ} (hxk : x + 2 * k ≤ n) : Fin (2 * k) ↪ Fin n :=
  ⟨fun i ↦ ⟨x + i.1, by omega⟩, fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩

@[simp]
private lemma embR_val {n k x : ℕ} (hxk : x + 2 * k ≤ n) (i : Fin (2 * k)) :
    (embR hxk i).1 = x + i.1 := rfl

private lemma splitHalfGraph_comap_embR {n k x : ℕ} (hxk : x + 2 * k ≤ n)
    (B : Fin x → Fin (n - x - 2 * k) → Prop) :
    (splitHalfGraph B).comap (embR hxk) = halfGraph k := by
  ext i j; have hi := i.2; have hj := j.2
  simp only [comap_adj, splitHalfGraph_adj, halfGraph_adj, (embR hxk).injective.ne_iff, embR_val]
  refine ⟨fun ⟨hne, h⟩ ↦ ⟨hne, ?_⟩, fun ⟨hne, h⟩ ↦ ⟨hne,
    Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega, by omega⟩))⟩⟩
  rcases h with h1 | h2 | h3 | ⟨hu, _, _⟩ | ⟨hv, _, _⟩ <;> omega

private noncomputable def adj01 {n : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin n) : ℕ := by
  classical exact if G.Adj u v then 1 else 0

private lemma adj01_comm {n : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin n) :
    adj01 G u v = adj01 G v u := by
  classical simp only [adj01]; exact if_congr (G.adj_comm u v) rfl rfl

private lemma ncard_neighborSet_eq_sum_adj01 {n : ℕ} (G : SimpleGraph (Fin n)) (u : Fin n) :
    (G.neighborSet u).ncard = ∑ v : Fin n, adj01 G u v := by
  classical
  rw [show G.neighborSet u = ↑(Finset.univ.filter (G.Adj u)) by ext v; simp,
    Set.ncard_coe_finset, Finset.card_filter]
  exact Finset.sum_congr rfl fun v _ ↦ by simp [adj01]

private lemma eq_of_le_of_eq_add {a b c : ℕ} (h1 : a ≤ b) (h2 : a = b + c) : a = b ∧ c = 0 := by
  omega

private lemma splitHalfGraph_rigidity {n k x : ℕ} (hxk : x + 2 * k ≤ n)
    (B : Fin x → Fin (n - x - 2 * k) → Prop) {H : SimpleGraph (Fin n)}
    (hH : H ∈ realizations (fun v ↦ ((splitHalfGraph B).neighborSet v).ncard)) :
    H.comap (embR hxk) = halfGraph k ∧
      (∀ i : Fin (2 * k), ∀ z : Fin n, ¬ (x ≤ z.1 ∧ z.1 < x + 2 * k) →
        adj01 H (embR hxk i) z = adj01 (splitHalfGraph B) (embR hxk i) z) := by
  classical
  let G₀ := splitHalfGraph B
  rw [mem_realizations_iff] at hH
  let X : Finset (Fin n) := Finset.univ.filter (·.1 < x)
  let XR : Finset (Fin n) := Finset.univ.filter (·.1 < x + 2 * k)
  let R : Finset (Fin n) := Finset.univ.map (embR hxk)
  let A : SimpleGraph (Fin n) → ℕ := fun G ↦ ∑ u ∈ X, ∑ v ∈ XR, adj01 G u v
  let M : SimpleGraph (Fin n) → ℕ := fun G ↦ ∑ u ∈ X, ∑ z ∈ XRᶜ, adj01 G u z
  let C : SimpleGraph (Fin n) → ℕ := fun G ↦ ∑ z ∈ XRᶜ, ∑ w ∈ Xᶜ, adj01 G z w
  have hX_sum : ∀ G : SimpleGraph (Fin n), ∑ u ∈ X, (G.neighborSet u).ncard = A G + M G :=
    fun G ↦ by
      simp_rw [ncard_neighborSet_eq_sum_adj01, ← Finset.sum_add_sum_compl XR (adj01 G _),
        Finset.sum_add_distrib]
      rfl
  have hY_sum : ∀ G : SimpleGraph (Fin n), ∑ z ∈ XRᶜ, (G.neighborSet z).ncard = M G + C G :=
    fun G ↦ by
      simp_rw [ncard_neighborSet_eq_sum_adj01, ← Finset.sum_add_sum_compl X (adj01 G _),
        Finset.sum_add_distrib]
      congr 1; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun z _ ↦ adj01_comm G z u
  have hAG₀ : ∀ u ∈ X, ∀ v ∈ XR, adj01 G₀ u v = if u ≠ v then 1 else 0 := fun u hu v hv ↦ by
    have hu' := (Finset.mem_filter.mp hu).2; have hv' := (Finset.mem_filter.mp hv).2
    simp only [adj01]; refine if_congr ⟨And.left, fun hne ↦ ⟨hne, Or.inl ⟨hu', hv'⟩⟩⟩ rfl rfl
  have hCG₀_term : ∀ z ∈ XRᶜ, ∀ w ∈ Xᶜ, adj01 G₀ z w = 0 := fun z hz w hw ↦ by
    have hz' : x + 2 * k ≤ z.1 := by simpa [XR] using hz
    have hw' : x ≤ w.1 := by simpa [X] using hw
    simp only [adj01, ite_eq_right_iff]; rintro ⟨_, h⟩
    rcases h with h1 | h2 | h3 | ⟨hu, _, _⟩ | ⟨hv, _, _⟩ <;> omega
  have hCG₀ : C G₀ = 0 := Finset.sum_eq_zero fun z hz ↦ Finset.sum_eq_zero (hCG₀_term z hz)
  have hAle_term : ∀ u ∈ X, ∀ v ∈ XR, adj01 H u v ≤ adj01 G₀ u v := fun u hu v hv ↦ by
    rw [hAG₀ u hu v hv]; simp only [adj01]
    by_cases hne : u ≠ v
    · split_ifs <;> omega
    · push Not at hne; subst hne; simp
  have hAle : A H ≤ A G₀ :=
    Finset.sum_le_sum fun u hu ↦ Finset.sum_le_sum fun v hv ↦ hAle_term u hu v hv
  have hAM : A H + M H = A G₀ + M G₀ := by
    rw [← hX_sum H, ← hX_sum G₀]; exact Finset.sum_congr rfl fun u _ ↦ hH u
  have hMC : M H + C H = M G₀ := by
    have := Finset.sum_congr (s₁ := XRᶜ) rfl fun z _ ↦ hH z
    rw [hY_sum H, hY_sum G₀, hCG₀, add_zero] at this; exact this
  have hAC : A H = A G₀ ∧ C H = 0 := eq_of_le_of_eq_add hAle (by omega)
  have hAH_eq : ∀ u ∈ X, ∀ v ∈ XR, adj01 H u v = adj01 G₀ u v := fun u hu v hv ↦ by
    have hrow := (Finset.sum_eq_sum_iff_of_le
      (fun u' hu' ↦ Finset.sum_le_sum fun v' hv' ↦ hAle_term u' hu' v' hv')).mp hAC.1 u hu
    exact (Finset.sum_eq_sum_iff_of_le (hAle_term u hu)).mp hrow v hv
  have hCH_eq : ∀ z ∈ XRᶜ, ∀ w ∈ Xᶜ, adj01 H z w = 0 := fun z hz w hw ↦ by
    have hrow := (Finset.sum_eq_zero_iff.mp hAC.2) z hz
    exact (Finset.sum_eq_zero_iff.mp hrow) w hw
  have hout : ∀ i : Fin (2 * k), ∀ z : Fin n, ¬ (x ≤ z.1 ∧ z.1 < x + 2 * k) →
      adj01 H (embR hxk i) z = adj01 G₀ (embR hxk i) z := fun i z hz ↦ by
    have hi := i.2
    have hwXR : embR hxk i ∈ XR := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hi]⟩
    have hwXc : embR hxk i ∈ Xᶜ := by simp [X]
    by_cases hzx : z.1 < x
    · rw [adj01_comm H, adj01_comm G₀]
      exact hAH_eq z (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzx⟩) (embR hxk i) hwXR
    · have hzXRc : z ∈ XRᶜ := by simp only [XR, Finset.mem_compl, Finset.mem_filter,
        Finset.mem_univ, true_and]; omega
      rw [adj01_comm H, adj01_comm G₀, hCH_eq z hzXRc _ hwXc, hCG₀_term z hzXRc _ hwXc]
  refine ⟨?_, hout⟩
  have hcomap_mem : H.comap (embR hxk) ∈ realizations (halfGraphSeq k) := by
    rw [mem_realizations_iff]; intro i
    have hmem_R : ∀ z : Fin n, z ∈ R ↔ x ≤ z.1 ∧ z.1 < x + 2 * k := fun z ↦ by
      simp only [R, Finset.mem_map, Finset.mem_univ, true_and]
      exact ⟨fun ⟨j, hj⟩ ↦ by subst hj; simp [j.2],
        fun hz ↦ ⟨⟨z.1 - x, by omega⟩, Fin.ext (by simp; omega)⟩⟩
    have hcompl_eq : ∑ z ∈ Rᶜ, adj01 H (embR hxk i) z = ∑ z ∈ Rᶜ, adj01 G₀ (embR hxk i) z :=
      Finset.sum_congr rfl fun z hz ↦ hout i z (by rwa [Finset.mem_compl, hmem_R] at hz)
    have htot := hH (embR hxk i)
    rw [ncard_neighborSet_eq_sum_adj01 H, ncard_neighborSet_eq_sum_adj01 G₀,
      ← Finset.sum_add_sum_compl R (adj01 H _), ← Finset.sum_add_sum_compl R (adj01 G₀ _),
      hcompl_eq] at htot
    have hR_eq : ∑ z ∈ R, adj01 H (embR hxk i) z = ∑ z ∈ R, adj01 G₀ (embR hxk i) z :=
      Nat.add_right_cancel htot
    have hcomap_sum : ∀ G : SimpleGraph (Fin n),
        ((G.comap (embR hxk)).neighborSet i).ncard = ∑ z ∈ R, adj01 G (embR hxk i) z := fun G ↦ by
      rw [ncard_neighborSet_eq_sum_adj01, Finset.sum_map Finset.univ (embR hxk)]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [adj01]
    rw [hcomap_sum H, hR_eq, ← hcomap_sum G₀, splitHalfGraph_comap_embR hxk B]
    exact (mem_realizations_iff.mp (halfGraph_mem_realizations k)) i
  exact Finset.mem_singleton.mp (realizations_halfGraphSeq_eq_singleton k ▸ hcomap_mem)

private def patchR {n k x : ℕ} (H : SimpleGraph (Fin n)) (K' : SimpleGraph (Fin (2 * k))) :
    SimpleGraph (Fin n) where
  Adj u v :=
    (∃ (hu : x ≤ u.1 ∧ u.1 < x + 2 * k) (hv : x ≤ v.1 ∧ v.1 < x + 2 * k),
      K'.Adj ⟨u.1 - x, by omega⟩ ⟨v.1 - x, by omega⟩) ∨
    (¬ ((x ≤ u.1 ∧ u.1 < x + 2 * k) ∧ (x ≤ v.1 ∧ v.1 < x + 2 * k)) ∧ H.Adj u v)
  symm := ⟨fun _ _ h ↦ h.elim (fun ⟨hu, hv, ha⟩ ↦ Or.inl ⟨hv, hu, ha.symm⟩)
    (fun ⟨hn, ha⟩ ↦ Or.inr ⟨fun hc ↦ hn ⟨hc.2, hc.1⟩, ha.symm⟩)⟩
  loopless := ⟨fun _ h ↦ h.elim (fun ⟨_, _, ha⟩ ↦ K'.loopless.irrefl _ ha)
    (fun ⟨_, ha⟩ ↦ H.loopless.irrefl _ ha)⟩

private lemma patchR_adj_of_not {n k x : ℕ} (H : SimpleGraph (Fin n))
    (K' : SimpleGraph (Fin (2 * k))) {u v : Fin n}
    (hn : ¬ ((x ≤ u.1 ∧ u.1 < x + 2 * k) ∧ (x ≤ v.1 ∧ v.1 < x + 2 * k))) :
    (patchR (x := x) H K').Adj u v ↔ H.Adj u v :=
  ⟨fun h ↦ h.elim (fun ⟨hu, hv, _⟩ ↦ (hn ⟨hu, hv⟩).elim) And.right, fun ha ↦ Or.inr ⟨hn, ha⟩⟩

private lemma patchR_comap_embR {n k x : ℕ} (hxk : x + 2 * k ≤ n) (H : SimpleGraph (Fin n))
    (K' : SimpleGraph (Fin (2 * k))) : (patchR (x := x) H K').comap (embR hxk) = K' := by
  ext i j; have hi := i.2; have hj := j.2
  change (patchR (x := x) H K').Adj (embR hxk i) (embR hxk j) ↔ K'.Adj i j
  have h1 : x ≤ (embR hxk i).1 ∧ (embR hxk i).1 < x + 2 * k := by simp [hi]
  have h2 : x ≤ (embR hxk j).1 ∧ (embR hxk j).1 < x + 2 * k := by simp [hj]
  have ei : (⟨(embR hxk i).1 - x, by omega⟩ : Fin (2 * k)) = i := Fin.ext (by simp)
  have ej : (⟨(embR hxk j).1 - x, by omega⟩ : Fin (2 * k)) = j := Fin.ext (by simp)
  refine ⟨fun h ↦ h.elim (fun ⟨_, _, ha⟩ ↦ by rwa [ei, ej] at ha)
    (fun ⟨hn, _⟩ ↦ (hn ⟨h1, h2⟩).elim), fun ha ↦ Or.inl ⟨h1, h2, by rwa [ei, ej]⟩⟩

/-- For every split-half-graph `splitHalfGraph B` with `x + 2 * k ≤ n`, its degree sequence `D`
satisfies `partialPPStrict (halfGraphSeq k) ≤ partialPPStrict D`. -/
theorem partialPPStrict_halfGraphSeq_le_splitHalfGraph {n k x : ℕ} (hxk : x + 2 * k ≤ n)
    (B : Fin x → Fin (n - x - 2 * k) → Prop) :
    partialPPStrict (halfGraphSeq k) ≤
      partialPPStrict (fun v ↦ ((splitHalfGraph B).neighborSet v).ncard) := by
  classical
  let G₀ := splitHalfGraph B
  let D : Fin n → ℕ := fun v ↦ (G₀.neighborSet v).ncard
  have hG₀ : G₀ ∈ realizations D := mem_realizations_iff.mpr fun _ ↦ rfl
  have hD_pos : 0 < #(realizations D) := Finset.card_pos.mpr ⟨G₀, hG₀⟩
  have hpair : ∀ p q : Fin (2 * k),
      #(realizations D) * #(realizations (perturbSeq (halfGraphSeq k) p q)) ≤
        #(realizations (perturbSeq D (embR hxk p) (embR hxk q))) := fun p q ↦ by
    rw [← Finset.card_product]
    refine Finset.card_le_card_of_injOn (fun HK ↦ patchR (x := x) HK.1 HK.2)
      (fun ⟨H, K'⟩ hHK ↦ ?_) (fun ⟨H₁, K₁⟩ h₁ ⟨H₂, K₂⟩ h₂ heq ↦ ?_)
    · rw [Finset.mem_coe, Finset.mem_product] at hHK
      rcases hHK with ⟨hH, hK'⟩
      obtain ⟨hHR, _⟩ := splitHalfGraph_rigidity hxk B hH
      rw [Finset.mem_coe, mem_realizations_iff]
      intro v
      let R : Finset (Fin n) := Finset.univ.map (embR hxk)
      have hmem_R : ∀ z : Fin n, z ∈ R ↔ x ≤ z.1 ∧ z.1 < x + 2 * k := fun z ↦ by
        simp only [R, Finset.mem_map, Finset.mem_univ, true_and]
        exact ⟨fun ⟨j, hj⟩ ↦ by subst hj; simp [j.2],
          fun hz ↦ ⟨⟨z.1 - x, by omega⟩, Fin.ext (by simp; omega)⟩⟩
      by_cases hvR : x ≤ v.1 ∧ v.1 < x + 2 * k
      · obtain ⟨i, rfl⟩ : ∃ i : Fin (2 * k), embR hxk i = v :=
          ⟨⟨v.1 - x, by omega⟩, Fin.ext (by simp; omega)⟩
        have hout_eq : ∑ z ∈ Rᶜ, adj01 (patchR (x := x) H K') (embR hxk i) z =
            ∑ z ∈ Rᶜ, adj01 H (embR hxk i) z :=
          Finset.sum_congr rfl fun z hz ↦ by
            have hzR : ¬ (x ≤ z.1 ∧ z.1 < x + 2 * k) := by rwa [Finset.mem_compl, hmem_R] at hz
            exact if_congr (patchR_adj_of_not H K' fun hc ↦ hzR hc.2) rfl rfl
        have hin_eq : ∀ G : SimpleGraph (Fin n),
            ∑ z ∈ R, adj01 G (embR hxk i) z = ((G.comap (embR hxk)).neighborSet i).ncard :=
          fun G ↦ by
            rw [ncard_neighborSet_eq_sum_adj01, Finset.sum_map Finset.univ (embR hxk)]
            exact Finset.sum_congr rfl fun j _ ↦ by simp [adj01]
        have hH_deg := mem_realizations_iff.mp hH (embR hxk i)
        rw [ncard_neighborSet_eq_sum_adj01 H, ← Finset.sum_add_sum_compl R (adj01 H _),
          hin_eq H, hHR, mem_realizations_iff.mp (halfGraph_mem_realizations k) i] at hH_deg
        rw [ncard_neighborSet_eq_sum_adj01, ← Finset.sum_add_sum_compl R, hout_eq,
          hin_eq, patchR_comap_embR hxk H K', mem_realizations_iff.mp hK' i,
          perturbSeq_apply, perturbSeq_apply, ← hH_deg,
          if_congr (embR hxk).injective.eq_iff rfl rfl,
          if_congr (embR hxk).injective.eq_iff rfl rfl]
        ring
      · have heq_v : ∀ z : Fin n, adj01 (patchR (x := x) H K') v z = adj01 H v z := fun z ↦
          if_congr (patchR_adj_of_not H K' fun hc ↦ hvR hc.1) rfl rfl
        have hnp : v ≠ embR hxk p := fun h ↦ hvR (by subst h; simp [p.2])
        have hnq : v ≠ embR hxk q := fun h ↦ hvR (by subst h; simp [q.2])
        rw [ncard_neighborSet_eq_sum_adj01, Finset.sum_congr rfl fun z _ ↦ heq_v z,
          ← ncard_neighborSet_eq_sum_adj01 H, mem_realizations_iff.mp hH v,
          perturbSeq_apply_of_ne _ hnp hnq]
    · rw [Finset.mem_coe, Finset.mem_product] at h₁ h₂
      dsimp only at heq
      have hK_eq : K₁ = K₂ := by
        rw [← patchR_comap_embR hxk H₁ K₁, ← patchR_comap_embR hxk H₂ K₂, heq]
      refine Prod.ext ?_ hK_eq
      obtain ⟨hHR₁, _⟩ := splitHalfGraph_rigidity hxk B h₁.1
      obtain ⟨hHR₂, _⟩ := splitHalfGraph_rigidity hxk B h₂.1
      ext u v
      by_cases huv : (x ≤ u.1 ∧ u.1 < x + 2 * k) ∧ (x ≤ v.1 ∧ v.1 < x + 2 * k)
      · obtain ⟨i, rfl⟩ : ∃ i : Fin (2 * k), embR hxk i = u :=
          ⟨⟨u.1 - x, by omega⟩, Fin.ext (by simp; omega)⟩
        obtain ⟨j, rfl⟩ : ∃ j : Fin (2 * k), embR hxk j = v :=
          ⟨⟨v.1 - x, by omega⟩, Fin.ext (by simp; omega)⟩
        change (H₁.comap (embR hxk)).Adj i j ↔ (H₂.comap (embR hxk)).Adj i j
        rw [hHR₁, hHR₂]
      · rw [← patchR_adj_of_not H₁ K₁ huv, ← patchR_adj_of_not H₂ K₂ huv, heq]
  let S := ∑ p' : Fin (2 * k), ∑ q' ∈ Finset.univ.filter (p' < ·),
    #(realizations (perturbSeq (halfGraphSeq k) p' q'))
  have hsum_nat : #(realizations D) * S ≤
      ∑ p : Fin n, ∑ q ∈ Finset.univ.filter (p < ·), #(realizations (perturbSeq D p q)) := by
    let g : Fin n → Fin n → ℕ := fun p q ↦ #(realizations (perturbSeq D p q))
    rw [Finset.mul_sum]
    calc ∑ p' : Fin (2 * k), #(realizations D) *
            ∑ q' ∈ Finset.univ.filter (p' < ·),
              #(realizations (perturbSeq (halfGraphSeq k) p' q'))
        ≤ ∑ p' : Fin (2 * k), ∑ q' ∈ Finset.univ.filter (p' < ·),
            g (embR hxk p') (embR hxk q') := by
          refine Finset.sum_le_sum fun p' _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun q' _ ↦ hpair p' q'
      _ ≤ ∑ p' : Fin (2 * k), ∑ q ∈ Finset.univ.filter (embR hxk p' < ·), g (embR hxk p') q := by
          refine Finset.sum_le_sum fun p' _ ↦ ?_
          rw [← Finset.sum_map (Finset.univ.filter (p' < ·)) (embR hxk) (g (embR hxk p'))]
          refine Finset.sum_le_sum_of_subset fun q hq ↦ ?_
          rcases Finset.mem_map.mp hq with ⟨q', hq', rfl⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Nat.add_lt_add_left (Finset.mem_filter.mp hq').2 x⟩
      _ = ∑ p ∈ Finset.univ.map (embR hxk), ∑ q ∈ Finset.univ.filter (p < ·), g p q :=
          (Finset.sum_map Finset.univ (embR hxk) fun p ↦
            ∑ q ∈ Finset.univ.filter (p < ·), g p q).symm
      _ ≤ ∑ p : Fin n, ∑ q ∈ Finset.univ.filter (p < ·), g p q :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have hhalf_eq : partialPPStrict (halfGraphSeq k) = (S : ℝ) := by
    rw [partialPPStrict_def, card_realizations_halfGraphSeq, Nat.cast_one]
    simp only [S, div_one, Nat.cast_sum]
  rw [hhalf_eq, partialPPStrict_def]
  simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← div_eq_mul_inv]
  rw [le_div_iff₀ (Nat.cast_pos.mpr hD_pos)]
  have hcast : ((#(realizations D) * S : ℕ) : ℝ) ≤
      ((∑ p : Fin n, ∑ q ∈ Finset.univ.filter (p < ·),
        #(realizations (perturbSeq D p q)) : ℕ) : ℝ) := by
    exact_mod_cast hsum_nat
  push_cast at hcast ⊢; change (S : ℝ) * (#(realizations D) : ℝ) ≤ _; linarith

private def embX {n k x : ℕ} (hxk : x + 2 * k ≤ n) : Fin x ↪ Fin n :=
  ⟨fun i ↦ ⟨i.1, by omega⟩, fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩

@[simp]
private lemma embX_val {n k x : ℕ} (hxk : x + 2 * k ≤ n) (i : Fin x) :
    (embX hxk i).1 = i.1 := rfl

private def embY {n k x : ℕ} (_hxk : x + 2 * k ≤ n) : Fin (n - x - 2 * k) ↪ Fin n :=
  ⟨fun j ↦ ⟨x + 2 * k + j.1, by omega⟩, fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩

@[simp]
private lemma embY_val {n k x : ℕ} (hxk : x + 2 * k ≤ n) (j : Fin (n - x - 2 * k)) :
    (embY hxk j).1 = x + 2 * k + j.1 := rfl

private lemma card_filter_val_lt {n a : ℕ} (ha : a ≤ n) :
    #(Finset.univ.filter fun v : Fin n ↦ v.1 < a) = a :=
  (Finset.card_bij (fun v _ ↦ v.1) (fun _ hv ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hv).2)
    (fun _ _ _ _ h ↦ Fin.ext h) (fun m hm ↦ ⟨⟨m, (Finset.mem_range.mp hm).trans_le ha⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)).trans
    (Finset.card_range a)

private lemma ncard_splitHalfGraph_X {n k x : ℕ} (hxk : x + 2 * k ≤ n)
    (B : Fin x → Fin (n - x - 2 * k) → Prop) [DecidableRel B] {v : Fin n} (hv : v.1 < x) :
    ((splitHalfGraph B).neighborSet v).ncard =
      x + 2 * k - 1 + #(Finset.univ.filter (B ⟨v.1, hv⟩)) := by
  let XR : Finset (Fin n) := Finset.univ.filter (·.1 < x + 2 * k)
  let S₁ : Finset (Fin n) := XR.erase v
  let S₂ : Finset (Fin n) := (Finset.univ.filter (B ⟨v.1, hv⟩)).map (embY hxk)
  have hset : (splitHalfGraph B).neighborSet v = ↑(S₁ ∪ S₂) := by
    ext w; have hw := w.2
    simp only [S₁, S₂, XR, mem_neighborSet, splitHalfGraph_adj, Finset.mem_coe,
      Finset.mem_union, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_map]
    refine ⟨fun ⟨hne, h⟩ ↦ ?_, ?_⟩
    · by_cases hwXR : w.1 < x + 2 * k
      · exact Or.inl ⟨hne.symm, hwXR⟩
      · rcases h with h1 | h2 | h3 | ⟨_, _, hB⟩ | ⟨_, _, _⟩
        · omega
        · omega
        · omega
        · exact Or.inr ⟨⟨w.1 - x - 2 * k, by omega⟩, hB, Fin.ext (by simp; omega)⟩
        · omega
    · rintro (⟨hne, hwXR⟩ | ⟨j, hB, rfl⟩)
      · exact ⟨hne.symm, Or.inl ⟨hv, hwXR⟩⟩
      · refine ⟨fun h ↦ by have := congrArg Fin.val h; simp only [embY_val] at this; omega,
          Or.inr (Or.inr (Or.inr (Or.inl ⟨hv, by simp only [embY_val]; omega, ?_⟩)))⟩
        have hj' : (⟨(embY hxk j).1 - x - 2 * k,
            by have := j.isLt; simp only [embY_val]; omega⟩ : Fin (n - x - 2 * k)) = j :=
          Fin.ext (by simp only [embY_val]; omega)
        rwa [hj']
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦ by
    have h1 := (Finset.mem_filter.mp (Finset.mem_erase.mp hw₁).2).2
    rcases Finset.mem_map.mp hw₂ with ⟨j, _, rfl⟩; simp at h1
  have hvXR : v ∈ XR := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
  rw [hset, Set.ncard_coe_finset, Finset.card_union_of_disjoint hdisj,
    Finset.card_erase_of_mem hvXR, card_filter_val_lt hxk, Finset.card_map]

private lemma ncard_splitHalfGraph_R {n k x : ℕ} (hxk : x + 2 * k ≤ n)
    (B : Fin x → Fin (n - x - 2 * k) → Prop) (i : Fin (2 * k)) :
    ((splitHalfGraph B).neighborSet (embR hxk i)).ncard = x + halfGraphSeq k i := by
  classical
  let X : Finset (Fin n) := Finset.univ.filter (·.1 < x)
  let S₂ : Finset (Fin n) :=
    (Finset.univ.filter ((halfGraph k).Adj i)).map (embR hxk)
  have hset : (splitHalfGraph B).neighborSet (embR hxk i) = ↑(X ∪ S₂) := by
    ext w; have hw := w.2; have hi := i.2
    simp only [X, S₂, mem_neighborSet, splitHalfGraph_adj, Finset.mem_coe, Finset.mem_union,
      Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    refine ⟨fun ⟨hne, h⟩ ↦ ?_, ?_⟩
    · by_cases hwx : w.1 < x
      · exact Or.inl hwx
      · rcases h with h1 | h2 | h3 | ⟨hu, _, _⟩ | ⟨hv, _, _⟩
        · simp only [embR_val] at h1; omega
        · exact Or.inl h2.1
        · refine Or.inr ⟨⟨w.1 - x, by omega⟩, ?_, Fin.ext (by simp only [embR_val]; omega)⟩
          rw [halfGraph_adj]
          simp only [embR_val] at h3
          exact ⟨fun hc ↦ hne (by
              rw [hc]; exact Fin.ext (by simp only [embR_val]; omega)),
            by dsimp; omega⟩
        · simp only [embR_val] at hu; omega
        · exact Or.inl hv
    · rintro (hwx | ⟨j, hj, rfl⟩)
      · exact ⟨fun hc ↦ by have := congrArg Fin.val hc; simp only [embR_val] at this; omega,
          Or.inr (Or.inl ⟨hwx, by simp only [embR_val]; omega⟩)⟩
      · have hj' := j.2
        rw [halfGraph_adj] at hj
        exact ⟨(embR hxk).injective.ne hj.1,
          Or.inr (Or.inr (Or.inl ⟨by simp only [embR_val]; omega, by simp only [embR_val]; omega,
            by simp only [embR_val]; omega, by simp only [embR_val]; omega,
            by simp only [embR_val]; omega⟩))⟩
  have hdisj : Disjoint X S₂ := Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦ by
    have h1 := (Finset.mem_filter.mp hw₁).2
    rcases Finset.mem_map.mp hw₂ with ⟨j, _, rfl⟩; simp at h1
  have hS₂ : #S₂ = halfGraphSeq k i := by
    rw [Finset.card_map, ← mem_realizations_iff.mp (halfGraph_mem_realizations k) i,
      (halfGraph k).ncard_neighborSet i, ← card_neighborFinset_eq_degree]
    congr 1; ext j; simp [mem_neighborFinset]
  rw [hset, Set.ncard_coe_finset, Finset.card_union_of_disjoint hdisj,
    card_filter_val_lt (by omega), hS₂]

private lemma ncard_splitHalfGraph_Y {n k x : ℕ} (hxk : x + 2 * k ≤ n)
    (B : Fin x → Fin (n - x - 2 * k) → Prop) [DecidableRel B] (j : Fin (n - x - 2 * k)) :
    ((splitHalfGraph B).neighborSet (embY hxk j)).ncard =
      #(Finset.univ.filter (B · j)) := by
  have hset : (splitHalfGraph B).neighborSet (embY hxk j) =
      ↑((Finset.univ.filter (B · j)).map (embX hxk)) := by
    ext w; have hw := w.2; have hj := j.2
    simp only [mem_neighborSet, splitHalfGraph_adj, Finset.mem_coe, Finset.mem_map,
      Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨_, h⟩ ↦ ?_, ?_⟩
    · rcases h with h1 | h2 | h3 | ⟨hu, _, _⟩ | ⟨hv, _, hB⟩
      · simp only [embY_val] at h1; omega
      · simp only [embY_val] at h2; omega
      · simp only [embY_val] at h3; omega
      · simp only [embY_val] at hu; omega
      · refine ⟨⟨w.1, hv⟩, ?_, Fin.ext rfl⟩
        have hj' : (⟨(embY hxk j).1 - x - 2 * k,
            by simp only [embY_val]; omega⟩ : Fin (n - x - 2 * k)) = j :=
          Fin.ext (by simp only [embY_val]; omega)
        rwa [← hj']
    · rintro ⟨i, hB, rfl⟩
      have hi := i.2
      refine ⟨fun hc ↦ by
          have := congrArg Fin.val hc; simp only [embX_val, embY_val] at this; omega,
        Or.inr (Or.inr (Or.inr (Or.inr ⟨hi, by simp only [embY_val]; omega, ?_⟩)))⟩
      have hj' : (⟨(embY hxk j).1 - x - 2 * k,
          by simp only [embY_val]; omega⟩ : Fin (n - x - 2 * k)) = j :=
        Fin.ext (by simp only [embY_val]; omega)
      rwa [hj']
  rw [hset, Set.ncard_coe_finset, Finset.card_map]

/-- Split-half-graph existence inside `simpleRegion`: under the balanced bipartite edge-count
bounds, there exists a graphical sequence `D` in
`simpleRegion n (2 * k ^ 2 + x * (x + 4 * k - 1) + 2 * e) c₁ c₂` with perturbation quotient at
least `partialPPStrict (halfGraphSeq k)`. -/
theorem exists_splitHalfGraph_in_simpleRegion {n k c₁ c₂ x e : ℕ}
    (hc₂ : 1 ≤ c₂) (hc₁₂ : c₂ ≤ c₁) (hc₁ : c₁ < n) (hx_lo : c₂ ≤ x)
    (hx_hi : x + 2 * k ≤ c₁ + 1) (he_lo : c₂ * (n - x - 2 * k) ≤ e)
    (he_hi : e ≤ x * (c₁ + 1 - (x + 2 * k))) :
    ∃ D ∈ simpleRegion n (2 * k ^ 2 + x * (x + 4 * k - 1) + 2 * e) c₁ c₂,
      IsGraphical D ∧ partialPPStrict (halfGraphSeq k) ≤ partialPPStrict D ∧
      partialPPStrict (halfGraphSeq k) ≤ partialPP D := by
  have hx1 : 1 ≤ x := hc₂.trans hx_lo
  have hxk : x + 2 * k ≤ n := hx_hi.trans hc₁
  let y := n - x - 2 * k
  obtain ⟨B, instDec, hB_card, hB_row, hB_col⟩ := exists_bipartite_degree_bounds
    (x := x) (y := y) (c₁ := c₁) (c₂ := c₂) (r := 2 * k) (e := e)
    hx1 (by omega) hx_hi he_lo he_hi
  let _ : DecidableRel B := instDec
  let G₀ := splitHalfGraph B
  let D : Fin n → ℕ := fun v ↦ (G₀.neighborSet v).ncard
  have hgr : IsGraphical D := nonempty_realizations_iff_isGraphical.mp ⟨G₀,
    mem_realizations_iff.mpr fun _ ↦ rfl⟩
  have hstrict := partialPPStrict_halfGraphSeq_le_splitHalfGraph hxk B
  have hbnd : ∀ v : Fin n, c₂ ≤ D v ∧ D v ≤ c₁ := fun v ↦ by
    have hv_lt := v.2
    by_cases hvx : v.1 < x
    · dsimp [D, G₀]; rw [ncard_splitHalfGraph_X hxk B hvx]
      obtain ⟨hr_lo, hr_hi⟩ := hB_row ⟨v.1, hvx⟩
      refine ⟨?_, by omega⟩
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · by_cases hxc₂ : x = c₂
        · by_cases hy0 : y = 0
          · exfalso; omega
          · have he_ge : x ≤ e := hxc₂ ▸ (Nat.le_mul_of_pos_right c₂ (Nat.pos_of_ne_zero hy0)).trans
              he_lo
            have hdiv1 : 1 ≤ e / x := (Nat.le_div_iff_mul_le hx1).mpr (by omega)
            omega
        · omega
      · omega
    · by_cases hvR : v.1 < x + 2 * k
      · obtain ⟨i, rfl⟩ : ∃ i : Fin (2 * k), embR hxk i = v :=
          ⟨⟨v.1 - x, by omega⟩, Fin.ext (by simp; omega)⟩
        have hi := i.2
        dsimp [D, G₀]; rw [ncard_splitHalfGraph_R hxk B i, halfGraphSeq_apply]
        split_ifs <;> omega
      · let j : Fin y := ⟨v.1 - x - 2 * k, by omega⟩
        have hv_eq : v = embY hxk j := Fin.ext (by simp [j]; omega)
        rw [hv_eq]; dsimp [D, G₀]; rw [ncard_splitHalfGraph_Y hxk B j]
        obtain ⟨hc_lo, hc_hi⟩ := hB_col j
        refine ⟨hc_lo, ?_⟩
        by_cases hxc₁ : x ≤ c₁
        · exact hc_hi.trans hxc₁
        · exfalso
          have hy_pos : 0 < y := Nat.zero_lt_of_lt j.isLt
          have he_pos : 0 < e := lt_of_lt_of_le (Nat.mul_pos hc₂ hy_pos) he_lo
          have hprod_pos : 0 < x * (c₁ + 1 - (x + 2 * k)) := lt_of_lt_of_le he_pos he_hi
          have hfac := Nat.pos_of_mul_pos_left hprod_pos
          omega
  have hsum : ∑ v : Fin n, D v = 2 * k ^ 2 + x * (x + 4 * k - 1) + 2 * e := by
    let SX : Finset (Fin n) := Finset.univ.map (embX hxk)
    let SR : Finset (Fin n) := Finset.univ.map (embR hxk)
    let SY : Finset (Fin n) := Finset.univ.map (embY hxk)
    have hpart : (Finset.univ : Finset (Fin n)) = SX ∪ (SR ∪ SY) := by
      ext v; have hv := v.2
      simp only [SX, SR, SY, Finset.mem_univ, Finset.mem_union, Finset.mem_map,
        true_and, true_iff]
      by_cases hvx : v.1 < x
      · exact Or.inl ⟨⟨v.1, hvx⟩, Fin.ext rfl⟩
      · by_cases hvR : v.1 < x + 2 * k
        · exact Or.inr (Or.inl ⟨⟨v.1 - x, by omega⟩, Fin.ext (by simp; omega)⟩)
        · exact Or.inr (Or.inr ⟨⟨v.1 - x - 2 * k, by omega⟩, Fin.ext (by simp; omega)⟩)
    have hd1 : Disjoint SX (SR ∪ SY) := Finset.disjoint_left.mpr fun v hv1 hv2 ↦ by
      rcases Finset.mem_map.mp hv1 with ⟨i, _, rfl⟩; have hi := i.2
      rcases Finset.mem_union.mp hv2 with hvR | hvY
      · rcases Finset.mem_map.mp hvR with ⟨r, _, h⟩
        have := congrArg Fin.val h; simp at this; omega
      · rcases Finset.mem_map.mp hvY with ⟨j, _, h⟩
        have := congrArg Fin.val h; simp at this; omega
    have hd2 : Disjoint SR SY := Finset.disjoint_left.mpr fun v hvR hvY ↦ by
      rcases Finset.mem_map.mp hvR with ⟨r, _, rfl⟩; have hr := r.2
      rcases Finset.mem_map.mp hvY with ⟨j, _, h⟩
      have := congrArg Fin.val h; simp at this; omega
    have hSX : ∑ v ∈ SX, D v = x * (x + 2 * k - 1) + e := by
      have hX_deg : ∀ i : Fin x,
          D (embX hxk i) = x + 2 * k - 1 + #(Finset.univ.filter (B i)) := fun i ↦ by
        have h := ncard_splitHalfGraph_X hxk B (v := embX hxk i)
          (by simp only [embX_val]; exact i.isLt)
        simp only [embX_val, Fin.eta] at h
        exact h
      rw [Finset.sum_map Finset.univ (embX hxk) D, Finset.sum_congr rfl fun i _ ↦ hX_deg i]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul]
      congr 1
      rw [← hB_card, show #(Finset.univ.filter fun p : Fin x × Fin y ↦ B p.1 p.2) =
          ∑ i : Fin x, #(Finset.univ.filter (B i)) by
        simp only [Finset.card_filter]; exact Fintype.sum_prod_type _]
    have hSR : ∑ v ∈ SR, D v = 2 * k * x + 2 * k ^ 2 := by
      rw [Finset.sum_map Finset.univ (embR hxk) D, Finset.sum_congr rfl fun i _ ↦
        ncard_splitHalfGraph_R hxk B i]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, sum_halfGraphSeq]
    have hSY : ∑ v ∈ SY, D v = e := by
      rw [Finset.sum_map Finset.univ (embY hxk) D, Finset.sum_congr rfl fun j _ ↦
        ncard_splitHalfGraph_Y hxk B j]
      rw [← hB_card, show #(Finset.univ.filter fun p : Fin x × Fin y ↦ B p.1 p.2) =
          ∑ j : Fin y, #(Finset.univ.filter (B · j)) by
        simp only [Finset.card_filter]; rw [Fintype.sum_prod_type, Finset.sum_comm]]
    rw [hpart, Finset.sum_union hd1, Finset.sum_union hd2, hSX, hSR, hSY]
    have hmul : x * (x + 2 * k - 1) + 2 * k * x = x * (x + 4 * k - 1) := by
      have h1 : x + 2 * k - 1 + 2 * k = x + 4 * k - 1 := by omega
      calc x * (x + 2 * k - 1) + 2 * k * x
          = x * ((x + 2 * k - 1) + 2 * k) := by ring
        _ = x * (x + 4 * k - 1) := by rw [h1]
    omega
  refine ⟨D, ?_, hgr, hstrict, hstrict.trans (partialPPStrict_le_partialPP D)⟩
  rw [mem_simpleRegion_iff]
  exact ⟨IsDegreeSeq.of_isGraphical hgr (fun i ↦ hc₂.trans (hbnd i).1), hbnd, hsum⟩

end SplitHalfGraph

end Papers.arxiv_2511_13564
