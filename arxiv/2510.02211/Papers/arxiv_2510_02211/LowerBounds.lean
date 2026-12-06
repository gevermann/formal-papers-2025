module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Imran Allie, Brandon du Preez, Dean Reagon, and Adriana Roux, "Bounds on the propagation radius
in power domination", arXiv:2510.02211v2 (2026-01-21), https://arxiv.org/abs/2510.02211.
Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Data.Rat.Lemmas
public import Papers.arxiv_2510_02211.Preliminaries

/-!
# Lower Bounds on Propagation Radius and the Sharpness Family $H(\Delta, \gamma_p, \mathrm{rad}_p)$

Liao's lower bound $\gamma_p(G) \ge \frac{n}{\mathrm{rad}_p(G) \cdot \Delta(G) + 1}$, the
rearranged lower bound $\mathrm{rad}_p(G) \ge \frac{n - \gamma_p(G)}{\gamma_p(G) \cdot \Delta(G)}$,
and the subdivided-star sharpness family $H(\Delta, \gamma_p, \mathrm{rad}_p)$ attaining equality
for every $\Delta \ge 3$, $\gamma_p \ge 1$, and $\mathrm{rad}_p \ge 1$ in Imran Allie, Brandon du
Preez, Dean Reagon, and Adriana Roux, *Bounds on the propagation radius in power domination*
(`arXiv:2510.02211v2`).

## Main declarations

- **Liao's lower bound on $\gamma_p(G)$ and rearranged lower bound on $\mathrm{rad}_p(G)$**:
  `Papers.arxiv_2510_02211.card_le_powerDominationNumber_mul_rad_mul_maxDegree_add_one`,
  `Papers.arxiv_2510_02211.div_le_powerDominationNumber`,
  `Papers.arxiv_2510_02211.rat_div_le_powerDominationNumber`,
  `Papers.arxiv_2510_02211.card_sub_powerDominationNumber_le`,
  `Papers.arxiv_2510_02211.div_le_propagationRadius`,
  `Papers.arxiv_2510_02211.rat_div_le_propagationRadius`,
  `Papers.arxiv_2510_02211.one_le_maxDegree_of_connected`,
  `Papers.arxiv_2510_02211.rat_div_le_propagationRadius_of_connected`,
  `Papers.arxiv_2510_02211.k1_maxDegree_eq_zero`.
- **Sharpness family $H(\Delta, g, r)$**:
  `Papers.arxiv_2510_02211.LowerSharpVertex`,
  `Papers.arxiv_2510_02211.lowerSharpVertexEquiv`,
  `Papers.arxiv_2510_02211.card_lowerSharpVertex`,
  `Papers.arxiv_2510_02211.lowerSharpAdj`,
  `Papers.arxiv_2510_02211.lowerSharpGraph`,
  `Papers.arxiv_2510_02211.connected_lowerSharpGraph`,
  `Papers.arxiv_2510_02211.maxDegree_lowerSharpGraph`,
  `Papers.arxiv_2510_02211.powerDominationNumber_lowerSharpGraph`,
  `Papers.arxiv_2510_02211.propagationRadius_lowerSharpGraph`,
  `Papers.arxiv_2510_02211.lowerSharpGraph_attains_lower_bound`.

## Source correspondence

- **Theorem 7.1** (`Bounds_on_the_propagation_radius_in_power_domination_v2.tex:1081–1087`):
  `Papers.arxiv_2510_02211.card_le_powerDominationNumber_mul_rad_mul_maxDegree_add_one`,
  `Papers.arxiv_2510_02211.div_le_powerDominationNumber`,
  `Papers.arxiv_2510_02211.rat_div_le_powerDominationNumber`.
- **Corollary 7.2** (`Bounds_on_the_propagation_radius_in_power_domination_v2.tex:1091–1097`):
  `Papers.arxiv_2510_02211.card_sub_powerDominationNumber_le`,
  `Papers.arxiv_2510_02211.div_le_propagationRadius`,
  `Papers.arxiv_2510_02211.rat_div_le_propagationRadius`,
  `Papers.arxiv_2510_02211.rat_div_le_propagationRadius_of_connected`.
- **Figure 10** (`Bounds_on_the_propagation_radius_in_power_domination_v2.tex:1103–1212`):
  `Papers.arxiv_2510_02211.LowerSharpVertex`,
  `Papers.arxiv_2510_02211.lowerSharpGraph`,
  `Papers.arxiv_2510_02211.connected_lowerSharpGraph`,
  `Papers.arxiv_2510_02211.maxDegree_lowerSharpGraph`,
  `Papers.arxiv_2510_02211.powerDominationNumber_lowerSharpGraph`,
  `Papers.arxiv_2510_02211.propagationRadius_lowerSharpGraph`,
  `Papers.arxiv_2510_02211.lowerSharpGraph_attains_lower_bound`.

## Formalization Notes

- **Zero-denominator guard in Corollary 7.2 (`arXiv:2510.02211v2`,
  `Bounds_on_the_propagation_radius_in_power_domination_v2.tex:1091–1097`)**: On $K_1$
  (`(⊥ : SimpleGraph (Fin 1))`), the graph is connected with order `1`, $\gamma_p(K_1) = 1$,
  $\mathrm{rad}_p(K_1) = 1$, and $\Delta(K_1) = 0$ (`Papers.arxiv_2510_02211.k1_maxDegree_eq_zero`),
  making the quotient $\frac{n - \gamma_p}{\gamma_p \cdot \Delta} = \frac{0}{0}$ undefined. The
  multiplicative form `card_sub_powerDominationNumber_le` and natural-number division form
  `div_le_propagationRadius` require no degree or connectivity hypothesis; the rational form
  `rat_div_le_propagationRadius` explicitly guards the denominator via `[Nonempty V]` and
  `1 ≤ G.maxDegree` (which holds automatically for every connected graph with `2 ≤ Fintype.card V`
  via `rat_div_le_propagationRadius_of_connected`).
-/

public section

namespace Papers.arxiv_2510_02211

open SimpleGraph

/-! ### 1. Liao's Lower Bound on $\gamma_p(G)$ and Rearranged Bound on $\mathrm{rad}_p(G)$ -/

section LowerBounds

variable {V : Type*}

private lemma powerDomSeq_mono_of_le (G : SimpleGraph V) (S : Set V) {m n : ℕ} (hmn : m ≤ n) :
    powerDomSeq G S m ⊆ powerDomSeq G S n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc]
    exact (ih (by omega)).trans (powerDomSeq_step_subset G S (m + d))

private lemma ncard_setNeighborSet_le_ncard_mul_maxDegree [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Set V) :
    (G.setNeighborSet S).ncard ≤ S.ncard * G.maxDegree := by
  classical
  have heq : G.setNeighborSet S =
      ((S.toFinset.biUnion (fun v ↦ G.neighborFinset v) : Finset V) : Set V) := by
    ext w
    simp [mem_setNeighborSet]
  have hSfin : S.toFinset.card = S.ncard := by
    rw [← Set.ncard_coe_finset S.toFinset, Set.coe_toFinset]
  rw [heq, Set.ncard_coe_finset]
  calc
    (S.toFinset.biUnion (fun v ↦ G.neighborFinset v)).card
      ≤ ∑ v ∈ S.toFinset, (G.neighborFinset v).card := Finset.card_biUnion_le
    _ ≤ ∑ _v ∈ S.toFinset, G.maxDegree :=
        Finset.sum_le_sum fun v _ ↦ G.degree_le_maxDegree v
    _ = S.ncard * G.maxDegree := by simp [hSfin]

private lemma ncard_setClosedNeighborSet_le_ncard_mul_maxDegree_add_one [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Set V) :
    (G.setClosedNeighborSet S).ncard ≤ S.ncard * (G.maxDegree + 1) := by
  rw [setClosedNeighborSet_def]
  calc
    (G.setNeighborSet S ∪ S).ncard
      ≤ (G.setNeighborSet S).ncard + S.ncard := Set.ncard_union_le _ _
    _ ≤ S.ncard * G.maxDegree + S.ncard :=
        Nat.add_le_add_right (ncard_setNeighborSet_le_ncard_mul_maxDegree G S) _
    _ = S.ncard * (G.maxDegree + 1) := by ring

private lemma ncard_liveSet_le_ncard_mul_maxDegree [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Set V) {i : ℕ} (hi : 1 ≤ i) :
    (liveSet G S i).ncard ≤ S.ncard * G.maxDegree := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hi
  induction d with
  | zero =>
    simp only [Nat.add_zero]
    rw [liveSet_one_eq_powerDomSeq_one_sdiff, powerDomSeq_one, setClosedNeighborSet_def]
    have hsub : (G.setNeighborSet S ∪ S) \ S ⊆ G.setNeighborSet S :=
      fun _ hw ↦ hw.1.resolve_right hw.2
    exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
      (ncard_setNeighborSet_le_ncard_mul_maxDegree G S)
  | succ d ih =>
    have hstep := ncard_liveSet_anti G S (by omega : 1 ≤ 1 + d) (by omega : 1 + d ≤ 1 + (d + 1))
    rw [← Nat.add_assoc]
    exact hstep.trans (ih (by omega))

private lemma ncard_powerDomSeq_le_of_pos [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Set V) {m : ℕ} (hm : 1 ≤ m) :
    (powerDomSeq G S m).ncard ≤ S.ncard * (m * G.maxDegree + 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction d with
  | zero =>
    simpa [powerDomSeq_one] using ncard_setClosedNeighborSet_le_ncard_mul_maxDegree_add_one G S
  | succ d ih =>
    have hsplit : powerDomSeq G S (1 + (d + 1)) =
        powerDomSeq G S (1 + d) ∪ (powerDomSeq G S (1 + (d + 1)) \ powerDomSeq G S (1 + d)) :=
      (Set.union_sdiff_cancel (powerDomSeq_step_subset G S (1 + d))).symm
    have hstep_le :
        (powerDomSeq G S (1 + (d + 1)) \ powerDomSeq G S (1 + d)).ncard ≤
          S.ncard * G.maxDegree := by
      rw [← Nat.add_assoc]
      exact (ncard_powerDomSeq_add_one_sdiff_le_liveSet G S (by omega)).trans
        (ncard_liveSet_le_ncard_mul_maxDegree G S (by omega))
    calc
      (powerDomSeq G S (1 + (d + 1))).ncard
        ≤ (powerDomSeq G S (1 + d)).ncard +
            (powerDomSeq G S (1 + (d + 1)) \ powerDomSeq G S (1 + d)).ncard := by
          conv_lhs => rw [hsplit]
          exact Set.ncard_union_le _ _
      _ ≤ S.ncard * ((1 + d) * G.maxDegree + 1) + S.ncard * G.maxDegree :=
          Nat.add_le_add (ih (by omega)) hstep_le
      _ = S.ncard * ((1 + (d + 1)) * G.maxDegree + 1) := by ring

/-- **Liao's Lower Bound (multiplicative form)**: for every finite graph `G`,
$|V(G)| \le \gamma_p(G) \cdot (\mathrm{rad}_p(G) \cdot \Delta(G) + 1)$. -/
theorem card_le_powerDominationNumber_mul_rad_mul_maxDegree_add_one
    [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Fintype.card V ≤
      powerDominationNumber G * (propagationRadius G * G.maxDegree + 1) := by
  obtain ⟨S, hS, hrad⟩ := exists_isOptimalPowerDominatingSet G
  rw [isMinimumPowerDominatingSet_iff] at hS
  obtain ⟨hpds, hcardS⟩ := hS
  have huniv : powerDomSeq G S (propagationRadius G) = Set.univ :=
    hrad ▸ hpds.powerDomSeq_propagationRadiusOf
  have hle := ncard_powerDomSeq_le_of_pos G S (one_le_propagationRadius G)
  rw [huniv, Set.ncard_univ, Nat.card_eq_fintype_card, hcardS] at hle
  exact hle

/-- **Liao's Lower Bound (natural-number division form)**: for every finite graph `G`,
$\lfloor |V(G)| / (\mathrm{rad}_p(G) \cdot \Delta(G) + 1) \rfloor \le \gamma_p(G)$. -/
theorem div_le_powerDominationNumber [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    Fintype.card V / (propagationRadius G * G.maxDegree + 1) ≤ powerDominationNumber G :=
  Nat.div_le_of_le_mul <| by
    simpa [Nat.mul_comm] using
      card_le_powerDominationNumber_mul_rad_mul_maxDegree_add_one G

/-- **Liao's Lower Bound (rational form)**: for every finite graph `G`,
$\frac{|V(G)|}{\mathrm{rad}_p(G) \cdot \Delta(G) + 1} \le \gamma_p(G)$ in $\mathbb{Q}$. -/
theorem rat_div_le_powerDominationNumber [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (Fintype.card V : ℚ) /
      ((propagationRadius G : ℚ) * (G.maxDegree : ℚ) + 1) ≤
        (powerDominationNumber G : ℚ) := by
  have hpos : (0 : ℚ) < (propagationRadius G : ℚ) * (G.maxDegree : ℚ) + 1 := by positivity
  rw [div_le_iff₀ hpos]
  exact_mod_cast
    card_le_powerDominationNumber_mul_rad_mul_maxDegree_add_one G

/-- **Lower Bound on Propagation Radius (multiplicative form)**: for every finite graph `G`,
$|V(G)| - \gamma_p(G) \le \gamma_p(G) \cdot \Delta(G) \cdot \mathrm{rad}_p(G)$. -/
theorem card_sub_powerDominationNumber_le [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    Fintype.card V - powerDominationNumber G ≤
      powerDominationNumber G * G.maxDegree * propagationRadius G := by
  have h := card_le_powerDominationNumber_mul_rad_mul_maxDegree_add_one G
  have hmul :
      powerDominationNumber G * (propagationRadius G * G.maxDegree + 1) =
        powerDominationNumber G * G.maxDegree * propagationRadius G +
          powerDominationNumber G := by ring
  omega

/-- **Lower Bound on Propagation Radius (natural-number division form)**: for every finite
graph `G`, $\lfloor (|V(G)| - \gamma_p(G)) / (\gamma_p(G) \cdot \Delta(G)) \rfloor \le
\mathrm{rad}_p(G)$. -/
theorem div_le_propagationRadius [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (Fintype.card V - powerDominationNumber G) /
      (powerDominationNumber G * G.maxDegree) ≤ propagationRadius G := by
  rcases eq_or_ne (powerDominationNumber G * G.maxDegree) 0 with h0 | hne
  · simp [h0]
  · exact Nat.div_le_of_le_mul <| by
      simpa [Nat.mul_comm] using card_sub_powerDominationNumber_le G

/-- **Lower Bound on Propagation Radius (rational form)**: for every nonempty finite graph `G` with
positive maximum degree (`1 ≤ G.maxDegree`),
$\frac{|V(G)| - \gamma_p(G)}{\gamma_p(G) \cdot \Delta(G)} \le \mathrm{rad}_p(G)$ in $\mathbb{Q}$. -/
theorem rat_div_le_propagationRadius [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hΔ : 1 ≤ G.maxDegree) :
    ((Fintype.card V : ℚ) - (powerDominationNumber G : ℚ)) /
      ((powerDominationNumber G : ℚ) * (G.maxDegree : ℚ)) ≤
        (propagationRadius G : ℚ) := by
  have hγ : 1 ≤ powerDominationNumber G := one_le_powerDominationNumber G
  have hpos : (0 : ℚ) < (powerDominationNumber G : ℚ) * (G.maxDegree : ℚ) := by
    have : (0 : ℚ) < (powerDominationNumber G : ℚ) := by exact_mod_cast hγ
    have : (0 : ℚ) < (G.maxDegree : ℚ) := by exact_mod_cast hΔ
    positivity
  rw [div_le_iff₀ hpos]
  have hnat := card_sub_powerDominationNumber_le G
  have hle : Fintype.card V ≤
      powerDominationNumber G * G.maxDegree * propagationRadius G +
        powerDominationNumber G := by omega
  have hrat : (Fintype.card V : ℚ) ≤
      (powerDominationNumber G : ℚ) * (G.maxDegree : ℚ) * (propagationRadius G : ℚ) +
        (powerDominationNumber G : ℚ) := by exact_mod_cast hle
  linarith

/-- Every connected finite graph `G` with at least two vertices has `1 ≤ G.maxDegree`. -/
theorem one_le_maxDegree_of_connected [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) : 1 ≤ G.maxDegree := by
  obtain ⟨u, v, huv⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card V)
  obtain ⟨p⟩ := hconn.preconnected u v
  cases p with
  | nil => exact absurd rfl huv
  | @cons _ w _ hadj _ =>
    have hpos : 0 < G.degree u := by
      rw [← G.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨w, (G.mem_neighborFinset u w).mpr hadj⟩
    exact Nat.succ_le_of_lt (lt_of_lt_of_le hpos (G.degree_le_maxDegree u))

/-- **Lower Bound on Propagation Radius (rational form, connected non-$K_1$ graphs)**: for every
connected finite graph `G` with at least two vertices (`G ≇ K₁`),
$\frac{|V(G)| - \gamma_p(G)}{\gamma_p(G) \cdot \Delta(G)} \le \mathrm{rad}_p(G)$ in $\mathbb{Q}$. -/
theorem rat_div_le_propagationRadius_of_connected [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    ((Fintype.card V : ℚ) - (powerDominationNumber G : ℚ)) /
      ((powerDominationNumber G : ℚ) * (G.maxDegree : ℚ)) ≤
        (propagationRadius G : ℚ) :=
  have : Nonempty V := hconn.nonempty
  rat_div_le_propagationRadius G (one_le_maxDegree_of_connected G hconn hcard)

/-- Certificate for $K_1$ (`(⊥ : SimpleGraph (Fin 1))`): $K_1$ is connected of order `1` with
$\gamma_p(K_1) = 1$, $\mathrm{rad}_p(K_1) = 1$, and $\Delta(K_1) = 0$, so the fractional denominator
$\gamma_p(K_1) \cdot \Delta(K_1)$ in Corollary 7.2 vanishes. -/
theorem k1_maxDegree_eq_zero :
    (⊥ : SimpleGraph (Fin 1)).Connected ∧
      Fintype.card (Fin 1) = 1 ∧
      powerDominationNumber (⊥ : SimpleGraph (Fin 1)) = 1 ∧
      propagationRadius (⊥ : SimpleGraph (Fin 1)) = 1 ∧
      (⊥ : SimpleGraph (Fin 1)).maxDegree = 0 := by
  have hconn : (⊥ : SimpleGraph (Fin 1)).Connected :=
    { preconnected := fun u v ↦ by rw [Subsingleton.elim u v] }
  have htop : (⊥ : SimpleGraph (Fin 1)) = ⊤ := by
    ext u v; simp [Subsingleton.elim u v]
  have hγ : powerDominationNumber (⊥ : SimpleGraph (Fin 1)) = 1 := by
    rw [htop]; exact powerDominationNumber_top
  have hrad : propagationRadius (⊥ : SimpleGraph (Fin 1)) = 1 := by
    refine le_antisymm ?_ (one_le_propagationRadius _)
    have hdom : (⊥ : SimpleGraph (Fin 1)).IsDominatingSet {0} :=
      fun v hv ↦ absurd (Subsingleton.elim v 0) hv
    have hpds : IsPowerDominatingSet (⊥ : SimpleGraph (Fin 1)) {0} :=
      IsDominatingSet.isPowerDominatingSet hdom
    have hmin : IsMinimumPowerDominatingSet (⊥ : SimpleGraph (Fin 1)) {0} :=
      ⟨hpds, by rw [Set.ncard_singleton, hγ]⟩
    exact (propagationRadius_le_propagationRadiusOf hmin).trans_eq
      ((propagationRadiusOf_eq_one_iff_isDominatingSet hpds).mpr hdom)
  refine ⟨hconn, Fintype.card_fin 1, hγ, hrad, ?_⟩
  rw [SimpleGraph.maxDegree_eq_zero_iff]

end LowerBounds

/-! ### 2. Sharpness Family $H(\Delta, g, r)$ -/

section LowerSharpFamily

/-- Vertex type of the subdivided-star sharpness graph $H(\Delta, g, r)$: `center i` is the hub
vertex $u_i$ of the `i`-th subdivided star, and `arm i j s` is the `(s + 1)`-th vertex along the
`j`-th subdivided arm of copy `i` (`0 ≤ s < r`, with `s = r - 1` being the leaf of that arm). -/
inductive LowerSharpVertex (Δ g r : ℕ) : Type
  | center (i : Fin g) : LowerSharpVertex Δ g r
  | arm (i : Fin g) (j : Fin Δ) (s : Fin r) : LowerSharpVertex Δ g r
  deriving DecidableEq

/-- Equivalence between `LowerSharpVertex Δ g r` and `Fin g ⊕ (Fin g × Fin Δ × Fin r)`. -/
def lowerSharpVertexEquiv (Δ g r : ℕ) :
    LowerSharpVertex Δ g r ≃ Fin g ⊕ (Fin g × Fin Δ × Fin r) where
  toFun
    | .center i => .inl i
    | .arm i j s => .inr (i, j, s)
  invFun
    | .inl i => .center i
    | .inr (i, j, s) => .arm i j s
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with i | ⟨i, j, s⟩ <;> rfl

/-- Finite type instance on `LowerSharpVertex Δ g r`. -/
instance instFintypeLowerSharpVertex (Δ g r : ℕ) : Fintype (LowerSharpVertex Δ g r) :=
  Fintype.ofEquiv _ (lowerSharpVertexEquiv Δ g r).symm

/-- Order of $H(\Delta, g, r)$: $|V(H(\Delta, g, r))| = g(r \cdot \Delta + 1)$. -/
theorem card_lowerSharpVertex (Δ g r : ℕ) :
    Fintype.card (LowerSharpVertex Δ g r) = g * (r * Δ + 1) := by
  rw [Fintype.card_congr (lowerSharpVertexEquiv Δ g r)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

/-- Adjacency predicate of $H(\Delta, g, r)$: each copy `i` is a subdivided star $K_{1,\Delta}$
with edges from `center i` to `arm i j 0` and path edges along each arm `j`, together with spine
edges joining the designated leaves `arm i 0 (r - 1)` and `arm (i + 1) 0 (r - 1)`. -/
@[expose] def lowerSharpAdj (Δ g r : ℕ) :
    LowerSharpVertex Δ g r → LowerSharpVertex Δ g r → Prop
  | .center i, .arm i' _ s => i = i' ∧ s.1 = 0
  | .arm i _ s, .center i' => i = i' ∧ s.1 = 0
  | .arm i j s, .arm i' j' s' =>
      (i = i' ∧ j = j' ∧ (s.1 + 1 = s'.1 ∨ s'.1 + 1 = s.1)) ∨
        (j.1 = 0 ∧ j'.1 = 0 ∧ s.1 + 1 = r ∧ s'.1 + 1 = r ∧
          (i.1 + 1 = i'.1 ∨ i'.1 + 1 = i.1))
  | _, _ => False

/-- Decidable adjacency instance for `lowerSharpAdj Δ g r`. -/
instance instDecidableRelLowerSharpAdj (Δ g r : ℕ) :
    DecidableRel (lowerSharpAdj Δ g r) := fun u v ↦ by
  cases u <;> cases v <;> dsimp only [lowerSharpAdj] <;> infer_instance

/-- The sharpness simple graph $H(\Delta, g, r)$. -/
@[expose] def lowerSharpGraph (Δ g r : ℕ) : SimpleGraph (LowerSharpVertex Δ g r) where
  Adj := lowerSharpAdj Δ g r
  symm := ⟨fun u v h ↦ by
    cases u <;> cases v <;> simp only [lowerSharpAdj, eq_comm] at h ⊢ <;> first | exact h | tauto⟩
  loopless := ⟨fun u h ↦ by
    cases u <;> simp only [lowerSharpAdj] at h; omega⟩

/-- Decidable adjacency instance for `lowerSharpGraph Δ g r`. -/
instance instDecidableRelLowerSharpGraphAdj (Δ g r : ℕ) :
    DecidableRel (lowerSharpGraph Δ g r).Adj := by
  dsimp only [lowerSharpGraph]
  infer_instance

lemma lowerSharpGraph_def (Δ g r : ℕ) :
    (lowerSharpGraph Δ g r).Adj = lowerSharpAdj Δ g r := by rfl

@[simp, grind =]
lemma lowerSharpGraph_adj (Δ g r : ℕ) (u v : LowerSharpVertex Δ g r) :
    (lowerSharpGraph Δ g r).Adj u v ↔ lowerSharpAdj Δ g r u v := Iff.rfl

/-- For every `1 ≤ Δ`, `1 ≤ g`, and `1 ≤ r`, the sharpness graph $H(\Delta, g, r)$ is
connected. -/
theorem connected_lowerSharpGraph {Δ g r : ℕ} (hΔ : 1 ≤ Δ) (hg : 1 ≤ g) (hr : 1 ≤ r) :
    (lowerSharpGraph Δ g r).Connected := by
  have hne : Nonempty (LowerSharpVertex Δ g r) := ⟨.center ⟨0, hg⟩⟩
  refine ⟨fun u v ↦ ?_⟩
  have hreach_center : ∀ (i : Fin g) (x : LowerSharpVertex Δ g r),
      ∀ (j : Fin Δ) (s : Fin r), x = .arm i j s →
        (lowerSharpGraph Δ g r).Reachable (.center i) x := by
    intro i x j s hx
    subst hx
    rcases s with ⟨s, hs⟩
    induction s with
    | zero =>
      exact Adj.reachable (by simp [lowerSharpAdj])
    | succ s ih =>
      refine (ih (by omega)).trans (Adj.reachable ?_)
      simp [lowerSharpAdj]
  have hreach_spine : ∀ m : ℕ, (hm : m < g) →
      (lowerSharpGraph Δ g r).Reachable (.center ⟨0, hg⟩) (.center ⟨m, hm⟩) := by
    intro m hm
    induction m with
    | zero => exact Reachable.refl _
    | succ m ih =>
      let j0 : Fin Δ := ⟨0, hΔ⟩
      let sr : Fin r := ⟨r - 1, by omega⟩
      have h1 : (lowerSharpGraph Δ g r).Reachable (.center ⟨m, by omega⟩)
          (.arm ⟨m, by omega⟩ j0 sr) :=
        hreach_center ⟨m, by omega⟩ _ j0 sr rfl
      have h2 : (lowerSharpGraph Δ g r).Adj (.arm ⟨m, by omega⟩ j0 sr)
          (.arm ⟨m + 1, hm⟩ j0 sr) := by
        simp only [lowerSharpGraph_adj, lowerSharpAdj, j0, sr]
        right
        exact ⟨trivial, trivial, by omega, by omega, Or.inl trivial⟩
      have h3 : (lowerSharpGraph Δ g r).Reachable (.arm ⟨m + 1, hm⟩ j0 sr)
          (.center ⟨m + 1, hm⟩) :=
        (hreach_center ⟨m + 1, hm⟩ _ j0 sr rfl).symm
      exact ((ih (by omega)).trans h1).trans (h2.reachable.trans h3)
  have hto0 : ∀ x : LowerSharpVertex Δ g r,
      (lowerSharpGraph Δ g r).Reachable (.center ⟨0, hg⟩) x := by
    intro x
    cases x with
    | center i => exact hreach_spine i.1 i.2
    | arm i j s => exact (hreach_spine i.1 i.2).trans (hreach_center i _ j s rfl)
  exact (hto0 u).symm.trans (hto0 v)

private lemma degree_center_lowerSharpGraph {Δ g r : ℕ} (hr : 1 ≤ r) (i : Fin g) :
    (lowerSharpGraph Δ g r).degree (.center i) = Δ := by
  rw [← ncard_neighborSet]
  have hset : (lowerSharpGraph Δ g r).neighborSet (.center i) =
      Set.range (fun j : Fin Δ ↦ LowerSharpVertex.arm i j ⟨0, hr⟩) := by
    ext x
    cases x with
    | center i' => simp [lowerSharpAdj]
    | arm i' j' s' =>
      simp only [mem_neighborSet, lowerSharpGraph_adj, lowerSharpAdj, Set.mem_range]
      refine ⟨fun ⟨hi, hs⟩ ↦ ⟨j', ?_⟩, fun ⟨j, hj⟩ ↦ ?_⟩
      · subst hi
        have hs0 : s' = ⟨0, hr⟩ := Fin.ext hs
        subst hs0
        rfl
      · cases hj
        exact ⟨rfl, rfl⟩
  rw [hset, Set.ncard_range_of_injective]
  · simp
  · intro j₁ j₂ h
    injection h

private lemma card_triple_finset_le {α : Type*} [DecidableEq α] (a b c : α) :
    ({a, b, c} : Finset α).card ≤ 3 :=
  (Finset.card_insert_le _ _).trans
    (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) 1)

private lemma degree_arm_le_three {Δ g r : ℕ} (i : Fin g) (j : Fin Δ) (s : Fin r) :
    (lowerSharpGraph Δ g r).degree (.arm i j s) ≤ 3 := by
  rw [← ncard_neighborSet]
  by_cases hspine : s.1 + 1 = r ∧ j.1 = 0
  · by_cases hr1 : r = 1
    · have hsub : (lowerSharpGraph Δ g r).neighborSet (.arm i j s) ⊆
          (({.center i,
            .arm ⟨i.1 - 1, by omega⟩ j s,
            .arm ⟨min (i.1 + 1) (g - 1), by omega⟩ j s} :
            Finset (LowerSharpVertex Δ g r)) : Set (LowerSharpVertex Δ g r)) := by
        intro x hx
        rw [mem_neighborSet, lowerSharpGraph_adj] at hx
        cases x with
        | center i' =>
          obtain ⟨rfl, _⟩ := hx
          simp
        | arm i' j' s' =>
          simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff, reduceCtorEq, false_or]
          rcases hx with ⟨rfl, rfl, hss⟩ | ⟨hj0, hj'0, _, _, hii⟩
          · omega
          · have hjj : j' = j := Fin.ext (hj'0.trans hj0.symm)
            have hss : s' = s := Fin.ext (by omega)
            subst hjj; subst hss
            rcases hii with h1 | h2
            · right; congr 1; ext; simp; omega
            · left; congr 1; ext; simp; omega
      refine (Set.ncard_le_ncard hsub (Set.toFinite _)).trans ?_
      rw [Set.ncard_coe_finset]
      exact card_triple_finset_le _ _ _
    · have hsub : (lowerSharpGraph Δ g r).neighborSet (.arm i j s) ⊆
          (({.arm i j ⟨s.1 - 1, by omega⟩,
            .arm ⟨i.1 - 1, by omega⟩ j s,
            .arm ⟨min (i.1 + 1) (g - 1), by omega⟩ j s} :
            Finset (LowerSharpVertex Δ g r)) : Set (LowerSharpVertex Δ g r)) := by
        intro x hx
        rw [mem_neighborSet, lowerSharpGraph_adj] at hx
        cases x with
        | center i' =>
          obtain ⟨_, hs0⟩ := hx
          omega
        | arm i' j' s' =>
          simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff]
          rcases hx with ⟨rfl, rfl, hss⟩ | ⟨hj0, hj'0, _, _, hii⟩
          · rcases hss with h1 | h2
            · omega
            · left; congr 1; ext; simp; omega
          · have hjj : j' = j := Fin.ext (hj'0.trans hj0.symm)
            have hss : s' = s := Fin.ext (by omega)
            subst hjj; subst hss
            rcases hii with h1 | h2
            · right; right; congr 1; ext; simp; omega
            · right; left; congr 1; ext; simp; omega
      refine (Set.ncard_le_ncard hsub (Set.toFinite _)).trans ?_
      rw [Set.ncard_coe_finset]
      exact card_triple_finset_le _ _ _
  · have hsub : (lowerSharpGraph Δ g r).neighborSet (.arm i j s) ⊆
        (({.center i,
          .arm i j ⟨s.1 - 1, by omega⟩,
          .arm i j ⟨min (s.1 + 1) (r - 1), by omega⟩} :
          Finset (LowerSharpVertex Δ g r)) : Set (LowerSharpVertex Δ g r)) := by
      intro x hx
      rw [mem_neighborSet, lowerSharpGraph_adj] at hx
      cases x with
      | center i' =>
        obtain ⟨rfl, _⟩ := hx
        simp
      | arm i' j' s' =>
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff, reduceCtorEq, false_or]
        rcases hx with ⟨rfl, rfl, hss⟩ | ⟨hj0, _, hsr, _, _⟩
        · rcases hss with h1 | h2
          · right; congr 1; ext; simp; omega
          · left; congr 1; ext; simp; omega
        · exfalso; exact hspine ⟨hsr, hj0⟩
    refine (Set.ncard_le_ncard hsub (Set.toFinite _)).trans ?_
    rw [Set.ncard_coe_finset]
    exact card_triple_finset_le _ _ _

/-- For every `3 ≤ Δ`, `1 ≤ g`, and `1 ≤ r`, $H(\Delta, g, r)$ has maximum degree `Δ`. -/
theorem maxDegree_lowerSharpGraph {Δ g r : ℕ} (hΔ : 3 ≤ Δ) (hg : 1 ≤ g) (hr : 1 ≤ r) :
    (lowerSharpGraph Δ g r).maxDegree = Δ := by
  refine le_antisymm ?_ ?_
  · refine (lowerSharpGraph Δ g r).maxDegree_le_of_forall_degree_le Δ fun v ↦ ?_
    cases v with
    | center i => exact (degree_center_lowerSharpGraph hr i).le
    | arm i j s => exact (degree_arm_le_three i j s).trans hΔ
  · exact (degree_center_lowerSharpGraph (Δ := Δ) (g := g) hr ⟨0, hg⟩).symm.trans_le
      ((lowerSharpGraph Δ g r).degree_le_maxDegree (.center ⟨0, hg⟩))

/-- The set of `g` hub vertices $\{u_0, \dots, u_{g-1}\}$ of $H(\Delta, g, r)$. -/
def lowerSharpCenters (Δ g r : ℕ) : Set (LowerSharpVertex Δ g r) :=
  Set.range LowerSharpVertex.center

theorem ncard_lowerSharpCenters (Δ g r : ℕ) :
    (lowerSharpCenters Δ g r).ncard = g := by
  rw [lowerSharpCenters, Set.ncard_range_of_injective]
  · simp
  · intro i₁ i₂ h
    injection h

private lemma lowerSharpCenters_powerDomSeq_stage {Δ g r t : ℕ} (ht : t < r) :
    ∀ (i : Fin g) (j : Fin Δ) (s : Fin r), s.1 ≤ t →
      LowerSharpVertex.arm i j s ∈
        powerDomSeq (lowerSharpGraph Δ g r) (lowerSharpCenters Δ g r) (t + 1) := by
  induction t with
  | zero =>
    intro i j s hs
    rw [powerDomSeq_one, mem_setClosedNeighborSet]
    right
    refine ⟨.center i, ⟨i, rfl⟩, ?_⟩
    simp only [lowerSharpGraph_adj, lowerSharpAdj]
    exact ⟨trivial, by omega⟩
  | succ t ih =>
    intro i j s hs
    rw [powerDomSeq_add_one_of_pos (lowerSharpGraph Δ g r) _ (by omega)]
    rcases Nat.lt_or_eq_of_le hs with hlt | heq
    · exact Or.inl (ih (by omega) i j s (by omega))
    · right
      let st : Fin r := ⟨t, by omega⟩
      have hst_mem : LowerSharpVertex.arm i j st ∈
          powerDomSeq (lowerSharpGraph Δ g r) (lowerSharpCenters Δ g r) (t + 1) :=
        ih (by omega) i j st le_rfl
      refine ⟨.arm i j st, hst_mem, ?_, ?_, fun w hadj hw_not ↦ ?_⟩
      · intro hmem
        have hdepth : ∀ (m : ℕ), m < r →
            ∀ x ∈ powerDomSeq (lowerSharpGraph Δ g r) (lowerSharpCenters Δ g r) (m + 1),
              ∀ (i' : Fin g) (j' : Fin Δ) (s' : Fin r), x = .arm i' j' s' → s'.1 ≤ m := by
          intro m hm
          induction m with
          | zero =>
            intro x hx i' j' s' hxeq
            subst hxeq
            rw [powerDomSeq_one, mem_setClosedNeighborSet] at hx
            rcases hx with ⟨i₀, hi₀⟩ | ⟨y, ⟨i₀, rfl⟩, hadj⟩
            · cases hi₀
            · simp only [lowerSharpGraph_adj, lowerSharpAdj] at hadj
              omega
          | succ m ihm =>
            intro x hx i' j' s' hxeq
            subst hxeq
            rw [powerDomSeq_add_one_of_pos (lowerSharpGraph Δ g r) _ (by omega),
              mem_zeroForcingStep] at hx
            rcases hx with hprev | ⟨u, hu_mem, _, hadj, _⟩
            · exact (ihm (by omega) _ hprev i' j' s' rfl).trans (Nat.le_succ _)
            · cases u with
              | center i₀ =>
                simp only [lowerSharpGraph_adj, lowerSharpAdj] at hadj
                omega
              | arm i₀ j₀ s₀ =>
                have hs₀_le : s₀.1 ≤ m := ihm (by omega) _ hu_mem i₀ j₀ s₀ rfl
                simp only [lowerSharpGraph_adj, lowerSharpAdj] at hadj
                rcases hadj with ⟨_, _, h1 | h2⟩ | ⟨_, _, hsr, _, _⟩
                · omega
                · omega
                · omega
        have := hdepth t (by omega) _ hmem i j s rfl
        omega
      · simp only [lowerSharpGraph_adj, lowerSharpAdj, st]
        left
        exact ⟨trivial, trivial, Or.inl (by omega)⟩
      · cases w with
        | center i' =>
          exfalso
          apply hw_not
          have h1 : LowerSharpVertex.center i' ∈
              powerDomSeq (lowerSharpGraph Δ g r) (lowerSharpCenters Δ g r) 1 := by
            rw [powerDomSeq_one, mem_setClosedNeighborSet]
            exact Or.inl ⟨i', rfl⟩
          exact powerDomSeq_mono_of_le (lowerSharpGraph Δ g r) _ (by omega) h1
        | arm i' j' s' =>
          simp only [lowerSharpGraph_adj, lowerSharpAdj, st] at hadj
          rcases hadj with ⟨rfl, rfl, h1 | h2⟩ | ⟨_, _, hsr, _, _⟩
          · congr 1
            ext
            omega
          · exfalso
            apply hw_not
            exact ih (by omega) i j s' (by omega)
          · omega

private lemma center_mem_powerDomSeq_one (Δ g r : ℕ) (i : Fin g) :
    LowerSharpVertex.center i ∈
      powerDomSeq (lowerSharpGraph Δ g r) (lowerSharpCenters Δ g r) 1 := by
  rw [powerDomSeq_one, mem_setClosedNeighborSet]
  exact Or.inl ⟨i, rfl⟩

/-- `lowerSharpCenters Δ g r` is a power dominating set of $H(\Delta, g, r)$ with propagation
radius at most `r`. -/
theorem isPowerDominatingSet_lowerSharpCenters {Δ g r : ℕ} (hr : 1 ≤ r) :
    IsPowerDominatingSet (lowerSharpGraph Δ g r) (lowerSharpCenters Δ g r) ∧
      propagationRadiusOf (lowerSharpGraph Δ g r) (lowerSharpCenters Δ g r) ≤ r := by
  rcases r with _ | m
  · omega
  · have hPr : powerDomSeq (lowerSharpGraph Δ g (m + 1)) (lowerSharpCenters Δ g (m + 1)) (m + 1) =
        Set.univ := by
      ext x
      simp only [Set.mem_univ, iff_true]
      cases x with
      | center i =>
        exact powerDomSeq_mono_of_le (lowerSharpGraph Δ g (m + 1)) _ (by omega)
          (center_mem_powerDomSeq_one Δ g (m + 1) i)
      | arm i j s =>
        exact lowerSharpCenters_powerDomSeq_stage (by omega) i j s (by omega)
    have hpds :
        IsPowerDominatingSet (lowerSharpGraph Δ g (m + 1)) (lowerSharpCenters Δ g (m + 1)) := by
      rw [isPowerDominatingSet_iff]
      exact Set.eq_univ_of_univ_subset
        (hPr ▸ powerDomSeq_subset_powerDomClosure (lowerSharpGraph Δ g (m + 1)) _ (m + 1))
    exact ⟨hpds, (propagationRadiusOf_le_iff hpds hr).mpr hPr⟩

private def lowerSharpCopy (Δ g r : ℕ) (i : Fin g) : Set (LowerSharpVertex Δ g r) :=
  {x | match x with
    | .center i' => i' = i
    | .arm i' _ _ => i' = i}

private lemma disjoint_lowerSharpCopy {Δ g r : ℕ} {i₁ i₂ : Fin g} (hne : i₁ ≠ i₂) :
    Disjoint (lowerSharpCopy Δ g r i₁) (lowerSharpCopy Δ g r i₂) := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  cases x with
  | center i' => exact hne (hx₁.symm.trans hx₂)
  | arm i' _ _ => exact hne (hx₁.symm.trans hx₂)

/-- For every `3 ≤ Δ` and `1 ≤ r`, $\gamma_p(H(\Delta, g, r)) = g$. -/
theorem powerDominationNumber_lowerSharpGraph {Δ g r : ℕ} (hΔ : 3 ≤ Δ) (hr : 1 ≤ r) :
    powerDominationNumber (lowerSharpGraph Δ g r) = g := by
  refine le_antisymm ?_ ?_
  · calc
      powerDominationNumber (lowerSharpGraph Δ g r)
        ≤ (lowerSharpCenters Δ g r).ncard :=
          powerDominationNumber_le_of_isPowerDominatingSet
            (isPowerDominatingSet_lowerSharpCenters hr).1
      _ = g := ncard_lowerSharpCenters Δ g r
  · rw [le_powerDominationNumber_iff]
    intro S hS
    by_contra hlt
    push Not at hlt
    have hex : ∃ i₀ : Fin g, Disjoint S (lowerSharpCopy Δ g r i₀) := by
      by_contra hall
      push Not at hall
      have hpick : ∀ i : Fin g, ∃ x ∈ S, x ∈ lowerSharpCopy Δ g r i := fun i ↦
        Set.not_disjoint_iff.mp (hall i)
      choose f hfS hfC using hpick
      have hinj : Function.Injective f := fun i₁ i₂ heq ↦ by
        by_contra hne
        exact Set.disjoint_left.mp (disjoint_lowerSharpCopy hne) (hfC i₁) (heq ▸ hfC i₂)
      have hsub : Set.range f ⊆ S := by
        rintro _ ⟨i, rfl⟩
        exact hfS i
      have hcard := (Set.ncard_range_of_injective hinj).symm.trans_le
        (Set.ncard_le_ncard hsub (Set.toFinite S))
      simp at hcard
      omega
    obtain ⟨i₀, hdisj⟩ := hex
    let j₁ : Fin Δ := ⟨1, by omega⟩
    let j₂ : Fin Δ := ⟨2, by omega⟩
    let B : Set (LowerSharpVertex Δ g r) :=
      {x | ∀ (j : Fin Δ) (s : Fin r), x ≠ .arm i₀ j s ∨ (j ≠ j₁ ∧ j ≠ j₂)}
    have hNB : (lowerSharpGraph Δ g r).setClosedNeighborSet S ⊆ B := by
      intro x hx j s
      by_cases hj_bad : j = j₁ ∨ j = j₂
      · left
        intro hxeq
        subst hxeq
        rw [mem_setClosedNeighborSet] at hx
        rcases hx with hxS | ⟨y, hyS, hadj⟩
        · exact Set.disjoint_left.mp hdisj hxS rfl
        · cases y with
          | center i' =>
            simp only [lowerSharpGraph_adj, lowerSharpAdj] at hadj
            obtain ⟨rfl, _⟩ := hadj
            exact Set.disjoint_left.mp hdisj hyS rfl
          | arm i' j' s' =>
            simp only [lowerSharpGraph_adj, lowerSharpAdj] at hadj
            rcases hadj with ⟨rfl, rfl, _⟩ | ⟨_, hjx0, _, _, _⟩
            · exact Set.disjoint_left.mp hdisj hyS rfl
            · rcases hj_bad with rfl | rfl <;> simp [j₁, j₂] at hjx0
      · push Not at hj_bad
        exact Or.inr hj_bad
    have hfix : (lowerSharpGraph Δ g r).zeroForcingStep B = B := by
      ext x
      simp only [mem_zeroForcingStep, or_iff_left_iff_imp]
      rintro ⟨u, huB, hxB, hadj, huniq⟩
      exfalso
      cases u with
      | center i' =>
        by_cases hi : i' = i₀
        · subst hi
          have h1_not : LowerSharpVertex.arm i' j₁ ⟨0, hr⟩ ∉ B := by
            intro hmem
            rcases hmem j₁ ⟨0, hr⟩ with hne | hne
            · exact hne rfl
            · exact hne.1 rfl
          have h2_not : LowerSharpVertex.arm i' j₂ ⟨0, hr⟩ ∉ B := by
            intro hmem
            rcases hmem j₂ ⟨0, hr⟩ with hne | hne
            · exact hne rfl
            · exact hne.2 rfl
          have heq1 := huniq (.arm i' j₁ ⟨0, hr⟩) (by simp [lowerSharpAdj]) h1_not
          have heq2 := huniq (.arm i' j₂ ⟨0, hr⟩) (by simp [lowerSharpAdj]) h2_not
          have h12 : j₁ = j₂ := by
            have := heq1.trans heq2.symm
            injection this
          simp [j₁, j₂] at h12
        · cases x with
          | center _ => simp [lowerSharpAdj] at hadj
          | arm ix jx sx =>
            simp only [lowerSharpGraph_adj, lowerSharpAdj] at hadj
            obtain ⟨rfl, _⟩ := hadj
            apply hxB
            intro j s
            exact Or.inl fun h ↦ by injection h with h'; exact hi h'
      | arm i' j' s' =>
        cases x with
        | center ic =>
          simp only [lowerSharpGraph_adj, lowerSharpAdj] at hadj
          obtain ⟨rfl, _⟩ := hadj
          apply hxB
          intro j s
          exact Or.inl (by simp)
        | arm ix jx sx =>
          simp only [lowerSharpGraph_adj, lowerSharpAdj] at hadj
          rcases hadj with ⟨rfl, rfl, _⟩ | ⟨_, hjx0, _, _, _⟩
          · apply hxB
            intro j s
            by_cases hxeq : LowerSharpVertex.arm i' j' sx = LowerSharpVertex.arm i₀ j s
            · injection hxeq with hi_eq hj_eq _
              subst hi_eq hj_eq
              rcases huB j' s' with hne | hne
              · exact absurd rfl hne
              · exact Or.inr hne
            · exact Or.inl hxeq
          · apply hxB
            intro j s
            by_cases hxeq : LowerSharpVertex.arm ix jx sx = LowerSharpVertex.arm i₀ j s
            · injection hxeq with _ hj_eq _
              subst hj_eq
              refine Or.inr ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩
              · have : (1 : ℕ) = 0 := (congrArg Fin.val h1).symm.trans hjx0
                omega
              · have : (2 : ℕ) = 0 := (congrArg Fin.val h2).symm.trans hjx0
                omega
            · exact Or.inl hxeq
    have hcl_sub : powerDomClosure (lowerSharpGraph Δ g r) S ⊆ B := by
      rw [powerDomClosure_def, zeroForcingClosure_def, Set.iUnion_subset_iff]
      intro n
      induction n with
      | zero => exact hNB
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact (zeroForcingStep_mono ih).trans_eq hfix
    have huniv := (isPowerDominatingSet_iff _ _).mp hS
    have hmem_out : LowerSharpVertex.arm i₀ j₁ ⟨0, hr⟩ ∈ B :=
      hcl_sub (huniv.symm ▸ Set.mem_univ _)
    rcases hmem_out j₁ ⟨0, hr⟩ with hne | hne
    · exact hne rfl
    · exact hne.1 rfl

/-- For every `3 ≤ Δ`, `1 ≤ g`, and `1 ≤ r`, $\mathrm{rad}_p(H(\Delta, g, r)) = r$. -/
theorem propagationRadius_lowerSharpGraph {Δ g r : ℕ} (hΔ : 3 ≤ Δ) (hg : 1 ≤ g) (hr : 1 ≤ r) :
    propagationRadius (lowerSharpGraph Δ g r) = r := by
  have : Nonempty (LowerSharpVertex Δ g r) := ⟨.center ⟨0, hg⟩⟩
  refine le_antisymm ?_ ?_
  · have hmin : IsMinimumPowerDominatingSet (lowerSharpGraph Δ g r) (lowerSharpCenters Δ g r) :=
      ⟨(isPowerDominatingSet_lowerSharpCenters hr).1,
        (ncard_lowerSharpCenters Δ g r).trans (powerDominationNumber_lowerSharpGraph hΔ hr).symm⟩
    exact (propagationRadius_le_propagationRadiusOf hmin).trans
      (isPowerDominatingSet_lowerSharpCenters hr).2
  · have hlb := card_sub_powerDominationNumber_le (lowerSharpGraph Δ g r)
    rw [card_lowerSharpVertex, powerDominationNumber_lowerSharpGraph hΔ hr,
      maxDegree_lowerSharpGraph hΔ hg hr] at hlb
    have hmul : g * (r * Δ + 1) - g = g * Δ * r := by
      have : g * (r * Δ + 1) = g * Δ * r + g := by ring
      omega
    rw [hmul] at hlb
    have hgΔ : 0 < g * Δ := by positivity
    exact Nat.le_of_mul_le_mul_left hlb hgΔ

/-- **Sharpness of Liao's Lower Bound and Propagation Radius Lower Bound**: for every `3 ≤ Δ`,
`1 ≤ g`, and `1 ≤ r`, $H(\Delta, g, r)$ is a connected graph of order $n = g(r \cdot \Delta + 1)$,
maximum degree $\Delta$, power domination number $g$, and propagation radius $r$, attaining exact
equality in both $\gamma_p(G) \ge \frac{n}{\mathrm{rad}_p(G) \cdot \Delta(G) + 1}$ and
$\mathrm{rad}_p(G) \ge \frac{n - \gamma_p(G)}{\gamma_p(G) \cdot \Delta(G)}$. -/
theorem lowerSharpGraph_attains_lower_bound {Δ g r : ℕ} (hΔ : 3 ≤ Δ) (hg : 1 ≤ g) (hr : 1 ≤ r) :
    (lowerSharpGraph Δ g r).Connected ∧
      Fintype.card (LowerSharpVertex Δ g r) = g * (r * Δ + 1) ∧
      (lowerSharpGraph Δ g r).maxDegree = Δ ∧
      powerDominationNumber (lowerSharpGraph Δ g r) = g ∧
      propagationRadius (lowerSharpGraph Δ g r) = r ∧
      (Fintype.card (LowerSharpVertex Δ g r) : ℚ) /
        ((propagationRadius (lowerSharpGraph Δ g r) : ℚ) *
          ((lowerSharpGraph Δ g r).maxDegree : ℚ) + 1) =
        (powerDominationNumber (lowerSharpGraph Δ g r) : ℚ) ∧
      ((Fintype.card (LowerSharpVertex Δ g r) : ℚ) -
        (powerDominationNumber (lowerSharpGraph Δ g r) : ℚ)) /
        ((powerDominationNumber (lowerSharpGraph Δ g r) : ℚ) *
          ((lowerSharpGraph Δ g r).maxDegree : ℚ)) =
        (propagationRadius (lowerSharpGraph Δ g r) : ℚ) := by
  have hconn := connected_lowerSharpGraph (by omega : 1 ≤ Δ) hg hr
  have hcard := card_lowerSharpVertex Δ g r
  have hmax := maxDegree_lowerSharpGraph hΔ hg hr
  have hγ := powerDominationNumber_lowerSharpGraph (g := g) hΔ hr
  have hrad := propagationRadius_lowerSharpGraph hΔ hg hr
  refine ⟨hconn, hcard, hmax, hγ, hrad, ?_, ?_⟩
  · rw [hcard, hrad, hmax, hγ]
    push_cast
    have hpos : ((r : ℚ) * (Δ : ℚ) + 1) ≠ 0 := by positivity
    field_simp [hpos]
  · rw [hcard, hrad, hmax, hγ]
    push_cast
    have hpos : ((g : ℚ) * (Δ : ℚ)) ≠ 0 := by
      have hgq : (0 : ℚ) < (g : ℚ) := by exact_mod_cast hg
      have hΔ_pos : 0 < Δ := by omega
      have hΔq : (0 : ℚ) < (Δ : ℚ) := by exact_mod_cast hΔ_pos
      positivity
    field_simp [hpos]
    ring

end LowerSharpFamily

end Papers.arxiv_2510_02211
