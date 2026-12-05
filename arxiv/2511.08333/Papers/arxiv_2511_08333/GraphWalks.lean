module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gary Greaves, Huu An Phan, "Characteristic
   polynomials of $\{\pm 1\}$-matrices modulo a power of $2$", arXiv:2511.08333 (v1),
   https://arxiv.org/abs/2511.08333. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Totient
public import Papers.arxiv_2511_08333.Basic
public import Papers.arxiv_2511_08333.PowerSums

import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.NumberTheory.Divisors

/-!
# Walk Counting, Harary–Schwenk Trace Congruence, and Cycle Walk Traces

Graph walk parity, odd-index characteristic polynomial parity, the Harary–Schwenk Burnside trace
congruence, and closed walk counts on cycle graphs for `arXiv:2511.08333v1` under standard Lean
axioms. Path-graph walk comparisons (`\label{pro:free_walk_of_path_graph}`,
`\label{pro:walk_of_odd_path_graph}`, `\label{pro:walk_of_even_path_graph}`) live in
`Papers.«arxiv-2511.08333».PathWalks`.

## Main declarations

- `Papers.«arxiv-2511.08333».adjMatrix_pow_apply_card_walk`,
  `Papers.«arxiv-2511.08333».mulVec_onesVec_eq_sum_card_walk`,
  `Papers.«arxiv-2511.08333».trace_adjMatrix_pow_eq_sum_card_closed_walk`,
  `Papers.«arxiv-2511.08333».walkOfVerts`, `Papers.«arxiv-2511.08333».prefixStepSum`,
  `Papers.«arxiv-2511.08333».card_bool_fun_filter_card`: walk counting, prefix step-sum, and
  Boolean-filter binomial helpers.
- `Papers.«arxiv-2511.08333».even_walkSum_adjMatrix`,
  `Papers.«arxiv-2511.08333».two_dvd_walkSum_adjMatrix`,
  `Papers.«arxiv-2511.08333».even_polyTopCoeff_charpoly_adjMatrix_of_odd`: parity of total
  $k$-walk counts (`\label{pro:evensumwalks}`) and odd-index descending coefficients of the
  adjacency characteristic polynomial (`[GY19, Corollary 3.7]`).
- `Papers.«arxiv-2511.08333».burnside_trace_congruence`: Harary–Schwenk Burnside trace congruence
  modulo $2N$ (`\label{thm:burnside}`).
- `Papers.«arxiv-2511.08333».trace_cycleGraph_pow`: closed walk counts on $C_n$ for $n \ge 3$ and
  $1 \le k \le n + 1$ (`\label{pro:trace:k_not_equal_n}`).

## Source correspondence

- `paper.tex` (`arXiv:2511.08333v1`):
  - Section 2 (`paper.tex:343-353`, `\label{thm:burnside}`): `burnside_trace_congruence`.
  - Section 2 (`paper.tex:361-369`, `\label{pro:evensumwalks}`): `even_walkSum_adjMatrix`,
    `even_polyTopCoeff_charpoly_adjMatrix_of_odd`.
  - Section 4 (`paper.tex:567-588`, `\label{pro:trace:k_not_equal_n}`): `trace_cycleGraph_pow`.

## Formalization notes

None in this module (see `Papers.«arxiv-2511.08333».PathWalks` and `## Formalization Notes` in
`Papers/arxiv-2511.08333/README.md` for Proposition 4.7(ii), `paper.tex:740-743`).
-/

public section

namespace Papers.arxiv_2511_08333

open Matrix Finset BigOperators

/-! ### Helper bridge between `SimpleGraph.Walk` and `G.toDigraph.adjMatrix ℤ` -/

/-- Entry $(u, v)$ of $A(\Gamma)^k$ equals the number of length-$k$ walks from $u$ to $v$. -/
theorem adjMatrix_pow_apply_card_walk {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (u v : V) :
    ((G.toDigraph.adjMatrix ℤ) ^ k) u v =
      (Fintype.card { p : G.Walk u v // p.length = k } : ℤ) := by
  rw [toDigraph_adjMatrix_int, SimpleGraph.adjMatrix_pow_apply_eq_card_walk]
  rfl

/-- Entry $v$ of $A(\Gamma)^k \mathbf{1}$ equals the number of length-$k$ walks starting at $v$. -/
theorem mulVec_onesVec_eq_sum_card_walk {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (v : V) :
    (((G.toDigraph.adjMatrix ℤ) ^ k) *ᵥ onesVec V) v =
      ∑ u : V, (Fintype.card { p : G.Walk v u // p.length = k } : ℤ) := by
  rw [Matrix.mulVec, dotProduct]
  refine sum_congr rfl fun u _ ↦ ?_
  rw [adjMatrix_pow_apply_card_walk, onesVec_apply, mul_one]

/-- Trace of $A(\Gamma)^k$ equals the total number of length-$k$ closed walks in $\Gamma$. -/
theorem trace_adjMatrix_pow_eq_sum_card_closed_walk {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    ((G.toDigraph.adjMatrix ℤ) ^ k).trace =
      ∑ v : V, (Fintype.card { p : G.Walk v v // p.length = k } : ℤ) := by
  rw [Matrix.trace]
  refine sum_congr rfl fun v _ ↦ ?_
  rw [Matrix.diag_apply, adjMatrix_pow_apply_card_walk]

/-! ### Proposition 2.6 (`pro:evensumwalks`) and Odd-Index Charpoly Parity -/

private theorem dotProduct_adjMatrix_self_even {V : Type*} [Fintype V]
    (G : SimpleGraph V) (y : V → ℤ) :
    Even (y ⬝ᵥ ((G.toDigraph.adjMatrix ℤ) *ᵥ y)) := by
  classical
  rw [toDigraph_adjMatrix_int, SimpleGraph.dotProduct_mulVec_adjMatrix,
    ← ZMod.intCast_eq_zero_iff_even]
  push_cast
  rw [← Fintype.sum_prod_type']
  refine Finset.sum_involution (fun x _ ↦ (x.2, x.1)) (fun x _ ↦ ?_) (fun x _ hne heq ↦ ?_)
    (fun _ _ ↦ mem_univ _) (fun _ _ ↦ rfl)
  · by_cases h : G.Adj x.1 x.2
    · have h' : G.Adj x.2 x.1 := G.adj_symm h
      simp [h, h', mul_comm (y x.2 : ZMod 2), ← two_mul, show (2 : ZMod 2) = 0 by decide]
    · simp [h, show ¬ G.Adj x.2 x.1 from fun h' ↦ h (G.adj_symm h')]
  · have hx : x.1 = x.2 := (congrArg Prod.fst heq).symm
    simp [hx] at hne

private theorem dotProduct_self_mod_two {V : Type*} [Fintype V] (y : V → ℤ) :
    (y ⬝ᵥ y : ℤ) ≡ ∑ v : V, y v [ZMOD 2] := by
  rw [dotProduct, Int.modEq_iff_dvd, ← sum_sub_distrib]
  refine Finset.dvd_sum fun v _ ↦ ?_
  rcases Int.even_or_odd (y v) with ⟨k, hk⟩ | ⟨k, hk⟩
  · exact ⟨-k * (y v - 1), by rw [hk]; ring⟩
  · exact ⟨-(y v * k), by rw [hk]; ring⟩

/-- Proposition 2.6 (`\label{pro:evensumwalks}`): for any simple graph $\Gamma$ and integer
$k \ge 1$, the total $k$-walk sum $\mathbf{1}^\top A(\Gamma)^k \mathbf{1}$ is even. -/
theorem even_walkSum_adjMatrix {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    ∀ {k : ℕ}, 1 ≤ k → Even (walkSum (G.toDigraph.adjMatrix ℤ) k) := by
  classical
  intro k hk
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    let A := G.toDigraph.adjMatrix ℤ
    have hAsymm : Aᵀ = A := by
      simp [A, toDigraph_adjMatrix_int, SimpleGraph.transpose_adjMatrix]
    rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
    · have hIH := ih m (by omega) (by omega)
      let y : V → ℤ := (A ^ m) *ᵥ onesVec V
      have hvec : onesVec V ᵥ* (A ^ m) = y := by
        rw [← show (A ^ m)ᵀ = A ^ m by rw [Matrix.transpose_pow, hAsymm], Matrix.vecMul_transpose]
      have hwalk : walkSum A (2 * m) = y ⬝ᵥ y := by
        rw [walkSum_def, show 2 * m = m + m from by omega, pow_add, ← Matrix.mulVec_mulVec,
          Matrix.dotProduct_mulVec, hvec]
      have hmod : (y ⬝ᵥ y : ℤ) ≡ walkSum A m [ZMOD 2] :=
        (dotProduct_self_mod_two y).trans (by simp [y, walkSum_def, dotProduct, mulVec])
      rw [show walkSum (G.toDigraph.adjMatrix ℤ) (2 * m) = walkSum A (2 * m) from rfl, hwalk]
      exact even_iff_two_dvd.mpr ((Int.ModEq.dvd_iff hmod).mpr (even_iff_two_dvd.mp hIH))
    · let y : V → ℤ := (A ^ m) *ᵥ onesVec V
      have hvec : onesVec V ᵥ* (A ^ m) = y := by
        rw [← show (A ^ m)ᵀ = A ^ m by rw [Matrix.transpose_pow, hAsymm], Matrix.vecMul_transpose]
      have hwalk : walkSum A (2 * m + 1) = y ⬝ᵥ (A *ᵥ y) := by
        rw [walkSum_def, show 2 * m + 1 = m + 1 + m from by omega, pow_add, pow_add, pow_one,
          ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hvec]
      rw [show walkSum (G.toDigraph.adjMatrix ℤ) (2 * m + 1) = walkSum A (2 * m + 1) from rfl,
        hwalk]
      exact dotProduct_adjMatrix_self_even G y

/-- Divisibility form of Proposition 2.6 (`\label{pro:evensumwalks}`). -/
theorem two_dvd_walkSum_adjMatrix {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {k : ℕ} (hk : 1 ≤ k) : (2 : ℤ) ∣ walkSum (G.toDigraph.adjMatrix ℤ) k :=
  even_iff_two_dvd.mp (even_walkSum_adjMatrix G hk)

private theorem trace_adjMatrix_pow_even_of_odd {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {k : ℕ} (hk : Odd k) :
    Even (((G.toDigraph.adjMatrix ℤ) ^ k).trace) := by
  classical
  rw [trace_adjMatrix_pow_eq_sum_card_closed_walk G k, ← ZMod.intCast_eq_zero_iff_even]
  push_cast
  refine Finset.sum_eq_zero fun v _ ↦ ?_
  rw [show (Fintype.card { p : G.Walk v v // p.length = k } : ZMod 2) =
    ∑ _p ∈ (univ : Finset { p : G.Walk v v // p.length = k }), (1 : ZMod 2) by simp]
  refine Finset.sum_involution (fun p _ ↦ ⟨p.1.reverse, by simpa using p.2⟩)
    (fun _ _ ↦ by decide) (fun p _ _ heq ↦ ?_) (fun _ _ ↦ mem_univ _)
    (fun p _ ↦ Subtype.ext p.1.reverse_reverse)
  have hrev : p.1.reverse = p.1 := congrArg Subtype.val heq
  rcases hk with ⟨m, hm⟩
  have hlen : p.1.length = 2 * m + 1 := p.2.trans hm
  have hget : p.1.getVert m = p.1.getVert (m + 1) := by
    conv_lhs => rw [← hrev]
    rw [p.1.getVert_reverse]
    congr 1; omega
  have hlt : m < p.1.length := by omega
  exact False.elim ((G.loopless.irrefl (p.1.getVert m)) (hget ▸ p.1.adj_getVert_succ hlt))

/-- `[GY19, Corollary 3.7]` (cited at `paper.tex:368`): for any simple graph $\Gamma$ and odd
$k \in \mathbb{N}$, the descending coefficient $\mathsf{c}_k(\mathrm{Char}_{A(\Gamma)})$ is
divisible by $2$. -/
theorem even_polyTopCoeff_charpoly_adjMatrix_of_odd {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    ∀ {k : ℕ}, Odd k → (2 : ℤ) ∣ polyTopCoeff (G.toDigraph.adjMatrix ℤ).charpoly k := by
  intro k hk
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    let A := G.toDigraph.adjMatrix ℤ
    have hnewt := intPolyPowerSum_monic_newton
      (Matrix.charpoly_monic A) (Nat.one_le_iff_ne_zero.mpr hk.pos.ne')
    have htr : (2 : ℤ) ∣ intPolyPowerSum A.charpoly k := by
      rw [intPolyPowerSum_charpoly_eq_trace_pow]
      exact even_iff_two_dvd.mp (trace_adjMatrix_pow_even_of_odd G hk)
    have hsum : (2 : ℤ) ∣ ∑ i ∈ Icc 1 (k - 1),
        polyTopCoeff A.charpoly i * intPolyPowerSum A.charpoly (k - i) := by
      refine Finset.dvd_sum fun i hi ↦ ?_
      rw [mem_Icc] at hi
      rcases Nat.even_or_odd i with ⟨b, rfl⟩ | hodd
      · rcases hk with ⟨a, rfl⟩
        refine dvd_mul_of_dvd_right ?_ _
        rw [intPolyPowerSum_charpoly_eq_trace_pow]
        exact even_iff_two_dvd.mp (trace_adjMatrix_pow_even_of_odd G ⟨a - b, by omega⟩)
      · exact dvd_mul_of_dvd_left (ih i (by omega) hodd) _
    have hkck : (2 : ℤ) ∣ (k : ℤ) * polyTopCoeff A.charpoly k := by
      rw [show (k : ℤ) * polyTopCoeff A.charpoly k = -(intPolyPowerSum A.charpoly k) -
        ∑ i ∈ Icc 1 (k - 1), polyTopCoeff A.charpoly i * intPolyPowerSum A.charpoly (k - i) by
        linarith]
      exact dvd_sub (dvd_neg.mpr htr) hsum
    rcases hk with ⟨m, hm⟩
    have hcop : IsCoprime (2 : ℤ) (k : ℤ) :=
      ⟨-(m : ℤ), 1, by rw [show (k : ℤ) = 2 * (m : ℤ) + 1 by exact_mod_cast hm]; ring⟩
    exact hcop.dvd_of_dvd_mul_left hkck

/-! ### Shared walk builder from vertex sequences -/

/-- Walk of length $k$ built recursively from a vertex sequence $f : \mathbb{N} \to V$ whose
consecutive vertices are adjacent. -/
def walkOfVerts {V : Type*} {G : SimpleGraph V} (f : ℕ → V) :
    ∀ k : ℕ, (∀ i < k, G.Adj (f i) (f (i + 1))) → G.Walk (f 0) (f k)
  | 0, _ => .nil
  | k + 1, hf => (walkOfVerts f k fun i hi ↦ hf i (by omega)).concat (hf k (by omega))

/-- Length of `walkOfVerts f k hf` equals $k$. -/
@[simp]
theorem length_walkOfVerts {V : Type*} {G : SimpleGraph V} (f : ℕ → V) (k : ℕ)
    (hf : ∀ i < k, G.Adj (f i) (f (i + 1))) : (walkOfVerts f k hf).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [walkOfVerts, ih]

/-- Vertex at step $j \le k$ along `walkOfVerts f k hf` equals $f(j)$. -/
theorem getVert_walkOfVerts {V : Type*} {G : SimpleGraph V} (f : ℕ → V) (k : ℕ)
    (hf : ∀ i < k, G.Adj (f i) (f (i + 1))) (j : ℕ) (hj : j ≤ k) :
    (walkOfVerts f k hf).getVert j = f j := by
  induction k with
  | zero =>
      obtain rfl : j = 0 := by omega
      rfl
  | succ k ih =>
      rcases Nat.lt_or_eq_of_le hj with hlt | rfl
      · simp only [walkOfVerts, SimpleGraph.Walk.concat_eq_append]
        rw [SimpleGraph.Walk.getVert_append',
          ite_eq_left_iff.mpr fun h ↦ absurd (by rw [length_walkOfVerts]; omega) h]
        exact ih _ (by omega)
      · have hgl := (walkOfVerts f (k + 1) hf).getVert_length
        rwa [length_walkOfVerts] at hgl

/-! ### Theorem 2.5 (`thm:burnside`): Harary–Schwenk Burnside Trace Congruence -/

private structure ClosedNWalk {V : Type*} (G : SimpleGraph V) (N : ℕ) where
  vert : ZMod N → V
  adj : ∀ i : ZMod N, G.Adj (vert i) (vert (i + 1))

private noncomputable instance instFintypeClosedNWalk {V : Type*} [Fintype V]
    (G : SimpleGraph V) (N : ℕ) [NeZero N] : Fintype (ClosedNWalk G N) := by
  classical
  exact Fintype.ofEquiv { f : ZMod N → V // ∀ i : ZMod N, G.Adj (f i) (f (i + 1)) }
    ⟨fun ⟨f, hf⟩ ↦ ⟨f, hf⟩, fun ⟨v, a⟩ ↦ ⟨v, a⟩, fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩

private theorem ClosedNWalk.ext {V : Type*} {G : SimpleGraph V} {N : ℕ}
    {w₁ w₂ : ClosedNWalk G N} (h : ∀ i : ZMod N, w₁.vert i = w₂.vert i) : w₁ = w₂ := by
  rcases w₁ with ⟨v₁, _⟩; rcases w₂ with ⟨v₂, _⟩
  obtain rfl : v₁ = v₂ := funext h; rfl

private lemma zmod_add_one_val {n : ℕ} [NeZero n] (x : ZMod n) :
    (x + 1).val = if x.val + 1 = n then 0 else x.val + 1 := by
  have hx := ZMod.val_lt x
  rw [ZMod.val_add, ZMod.val_one_eq_one_mod]
  split_ifs with h
  · rcases eq_or_ne n 1 with rfl | hn1
    · simp [show x.val = 0 by omega]
    · rw [Nat.mod_eq_of_lt (by omega : 1 < n), h, Nat.mod_self]
  · rw [Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt (by omega)]

private noncomputable def closedWalkEquivClosedNWalk {V : Type*} (G : SimpleGraph V)
    {d : ℕ} (hd : 1 ≤ d) :
    (Σ v : V, { p : G.Walk v v // p.length = d }) ≃ ClosedNWalk G d := by
  have : NeZero d := ⟨by omega⟩
  let toF : (Σ v : V, { p : G.Walk v v // p.length = d }) → ClosedNWalk G d :=
    fun ⟨_, p, hp⟩ ↦
      { vert := fun i ↦ p.getVert i.val
        adj := fun i ↦ by
          have hiv : i.val < d := ZMod.val_lt i
          rw [zmod_add_one_val]
          split_ifs with hlast
          · have hadj := p.adj_getVert_succ (by omega : i.val < p.length)
            rwa [show p.getVert (i.val + 1) = p.getVert 0 by
              rw [hlast, ← hp, p.getVert_length, p.getVert_zero]] at hadj
          · exact p.adj_getVert_succ (by omega : i.val < p.length) }
  refine Equiv.ofBijective toF ⟨?_, ?_⟩
  · rintro ⟨v₁, p₁, hp₁⟩ ⟨v₂, p₂, hp₂⟩ heq
    have hget : ∀ k : ZMod d, p₁.getVert k.val = p₂.getVert k.val :=
      fun k ↦ congrArg (fun w : ClosedNWalk G d ↦ w.vert k) heq
    obtain rfl : v₁ = v₂ := by simpa [p₁.getVert_zero, p₂.getVert_zero] using hget 0
    congr 1; apply Subtype.ext
    refine SimpleGraph.Walk.ext_getVert_le_length (by rw [hp₁, hp₂]) fun k hk ↦ ?_
    have hk' : k ≤ d := by simpa [hp₁] using hk
    rcases eq_or_lt_of_le hk' with rfl | hklt
    · simpa [hp₁, hp₂] using p₁.getVert_length.trans p₂.getVert_length.symm
    · simpa [ZMod.val_cast_of_lt hklt] using hget (k : ZMod d)
  · intro f
    have hadj : ∀ i < d, G.Adj (f.vert (i : ZMod d)) (f.vert ((i + 1 : ℕ) : ZMod d)) :=
      fun i _ ↦ by simpa [Nat.cast_add, Nat.cast_one] using f.adj (i : ZMod d)
    refine ⟨⟨f.vert 0, (walkOfVerts (fun i ↦ f.vert i) d hadj).copy (by simp) (by simp),
      by simp [length_walkOfVerts]⟩, ClosedNWalk.ext fun i ↦ ?_⟩
    dsimp [toF]
    rw [SimpleGraph.Walk.getVert_copy, getVert_walkOfVerts _ d hadj i.val (ZMod.val_lt i).le]
    simp

private theorem card_closedNWalk_eq_trace {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {d : ℕ} [NeZero d] (hd : 1 ≤ d) :
    (Fintype.card (ClosedNWalk G d) : ℤ) = ((G.toDigraph.adjMatrix ℤ) ^ d).trace := by
  classical
  rw [trace_adjMatrix_pow_eq_sum_card_closed_walk G d, ← Nat.cast_sum, ← Fintype.card_sigma]
  exact congrArg Nat.cast (Fintype.card_congr (closedWalkEquivClosedNWalk G hd).symm)

private def dihedralSMul {V : Type*} {G : SimpleGraph V} {N : ℕ}
    (g : DihedralGroup N) (f : ClosedNWalk G N) : ClosedNWalk G N :=
  match g with
  | .r i => ⟨fun x ↦ f.vert (x + i), fun x ↦ by have h := f.adj (x + i); rwa [add_right_comm] at h⟩
  | .sr i => ⟨fun x ↦ f.vert (i - x), fun x ↦ by
      have hadj := G.adj_symm (f.adj (i - (x + 1)))
      rwa [show i - (x + 1) + 1 = i - x by ring] at hadj⟩

private instance instMulActionDihedralClosedNWalk {V : Type*} (G : SimpleGraph V) (N : ℕ) :
    MulAction (DihedralGroup N) (ClosedNWalk G N) where
  smul := dihedralSMul
  one_smul f := by
    rw [DihedralGroup.one_def]
    exact ClosedNWalk.ext fun x ↦ by change f.vert (x + 0) = f.vert x; rw [add_zero]
  mul_smul g₁ g₂ f := by
    cases g₁ with
    | r i =>
      cases g₂ with
      | r j =>
        rw [DihedralGroup.r_mul_r]
        exact ClosedNWalk.ext fun x ↦ by
          change f.vert (x + (i + j)) = f.vert (x + i + j); congr 1; ring
      | sr j =>
        rw [DihedralGroup.r_mul_sr]
        exact ClosedNWalk.ext fun x ↦ by
          change f.vert (j - i - x) = f.vert (j - (x + i)); congr 1; ring
    | sr i =>
      cases g₂ with
      | r j =>
        rw [DihedralGroup.sr_mul_r]
        exact ClosedNWalk.ext fun x ↦ by
          change f.vert (i + j - x) = f.vert (i - x + j); congr 1; ring
      | sr j =>
        rw [DihedralGroup.sr_mul_sr]
        exact ClosedNWalk.ext fun x ↦ by
          change f.vert (x + (j - i)) = f.vert (j - (i - x)); congr 1; ring

private theorem zmod_periodic_iff_gcd_eq {N : ℕ} [NeZero N] {V : Type*} (f : ZMod N → V)
    (i : ZMod N) :
    (∀ x : ZMod N, f (x + i) = f x) ↔
      ∀ x : ZMod N, f (x + (Nat.gcd i.val N : ZMod N)) = f x := by
  have step_nat : ∀ a : ZMod N, (∀ y : ZMod N, f (y + a) = f y) →
      ∀ m : ℕ, ∀ y : ZMod N, f (y + (m : ZMod N) * a) = f y := by
    intro a ha m
    induction m with
    | zero => intro y; simp
    | succ m ih => intro y; rw [show y + ((m + 1 : ℕ) : ZMod N) * a =
        (y + (m : ZMod N) * a) + a by push_cast; ring, ha, ih]
  constructor
  · intro h x
    have hmul_int : ∀ z : ℤ, ∀ y : ZMod N, f (y + (z : ZMod N) * i) = f y := fun z y ↦ by
      rcases Int.eq_nat_or_neg z with ⟨m, rfl | rfl⟩
      · simpa using step_nat i h m y
      · have hrev := (step_nat i h m (y + (-(m : ℕ) : ℤ) * i)).symm
        rwa [show (y + ((-(m : ℕ) : ℤ) : ZMod N) * i) + (m : ZMod N) * i = y by
          push_cast; ring] at hrev
    have hbez := congrArg (Int.cast (R := ZMod N)) (Nat.gcd_eq_gcd_ab i.val N)
    simp only [Int.cast_natCast, Int.cast_add, Int.cast_mul, ZMod.natCast_self, zero_mul,
      add_zero, ZMod.natCast_zmod_val] at hbez
    rw [hbez, mul_comm]
    exact hmul_int (i.val.gcdA N) x
  · intro h x
    rcases Nat.gcd_dvd_left i.val N with ⟨q, hq⟩
    have hi : i = (q : ZMod N) * (Nat.gcd i.val N : ZMod N) := by
      have hq' : (i.val : ZMod N) = ((Nat.gcd i.val N * q : ℕ) : ZMod N) := congrArg Nat.cast hq
      calc i = (i.val : ZMod N) := (ZMod.natCast_zmod_val i).symm
        _ = ((Nat.gcd i.val N * q : ℕ) : ZMod N) := hq'
        _ = (q : ZMod N) * (Nat.gcd i.val N : ZMod N) := by push_cast; ring
    rw [hi]
    exact step_nat _ h q x

private def fixedByRotationEquiv {V : Type*} (G : SimpleGraph V) {N d : ℕ}
    (hN : 1 ≤ N) (hd : d ∣ N) (i : ZMod N) (hi : Nat.gcd i.val N = d) :
    MulAction.fixedBy (ClosedNWalk G N) (DihedralGroup.r i) ≃ ClosedNWalk G d := by
  have : NeZero N := ⟨by omega⟩
  have hd1 : 1 ≤ d := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; rw [zero_dvd_iff] at hd; omega
  have : NeZero d := ⟨by omega⟩
  let castND : ZMod N →+* ZMod d := ZMod.castHom hd (ZMod d)
  have hcast_nat : ∀ a : ℕ, castND (a : ZMod N) = (a : ZMod d) := fun a ↦ by
    rw [ZMod.castHom_apply, ZMod.cast_natCast hd a]
  have get_per : ∀ (f : ClosedNWalk G N),
      f ∈ MulAction.fixedBy (ClosedNWalk G N) (DihedralGroup.r i) →
      ∀ y : ZMod N, f.vert (y + (d : ZMod N)) = f.vert y := fun f hf ↦ by
    simpa [hi] using (zmod_periodic_iff_gcd_eq f.vert i).mp
      fun y ↦ congrArg (fun w : ClosedNWalk G N ↦ w.vert y) hf
  refine
    { toFun := fun ⟨f, hf⟩ ↦
        { vert := fun x ↦ f.vert (x.val : ZMod N)
          adj := fun x ↦ by
            have hxd : x.val < d := ZMod.val_lt x
            rw [zmod_add_one_val]
            split_ifs with hlast
            · have hadj := f.adj (x.val : ZMod N)
              rw [show ((x.val : ZMod N) + 1) = (d : ZMod N) by norm_cast; rw [hlast]] at hadj
              have h0d := get_per f hf 0
              rw [zero_add] at h0d
              simpa [h0d] using hadj
            · push_cast; exact f.adj (x.val : ZMod N) }
      invFun := fun g ↦
        ⟨{ vert := fun x ↦ g.vert (castND x)
           adj := fun x ↦ by simpa [map_add, map_one] using g.adj (castND x) }, by
          rw [MulAction.mem_fixedBy]
          refine ClosedNWalk.ext fun x ↦ ?_
          change g.vert (castND (x + i)) = g.vert (castND x)
          have hid : d ∣ i.val := by rw [← hi]; exact Nat.gcd_dvd_left i.val N
          have hci : castND i = 0 := by
            rw [← ZMod.natCast_zmod_val i, hcast_nat, ZMod.natCast_eq_zero_iff]; exact hid
          rw [map_add, hci, add_zero]⟩
      left_inv := fun ⟨f, hf⟩ ↦ Subtype.ext (ClosedNWalk.ext fun x ↦ by
        dsimp
        have hper := get_per f hf
        have hmul : ∀ q : ℕ, ∀ y : ZMod N, f.vert (y + (q * d : ℕ)) = f.vert y := fun q ↦ by
          induction q with
          | zero => intro y; simp
          | succ q ih => intro y; rw [show y + (((q + 1) * d : ℕ) : ZMod N) =
              (y + ((q * d : ℕ) : ZMod N)) + (d : ZMod N) by push_cast; ring, hper, ih]
        have hval_cast : (castND x).val = x.val % d := by
          have h0 : castND x = (x.val : ZMod d) := by
            conv_lhs => rw [← ZMod.natCast_zmod_val x]; exact hcast_nat x.val
          rw [h0, ZMod.val_natCast]
        have hx_eq : x = ((x.val % d : ℕ) : ZMod N) + (((x.val / d) * d : ℕ) : ZMod N) := by
          calc x = (x.val : ZMod N) := (ZMod.natCast_zmod_val x).symm
            _ = ((d * (x.val / d) + x.val % d : ℕ) : ZMod N) := by rw [Nat.div_add_mod]
            _ = _ := by push_cast; ring
        rw [hval_cast]; conv_rhs => rw [hx_eq]; rw [hmul])
      right_inv := fun g ↦ ClosedNWalk.ext fun x ↦ by
        dsimp; rw [hcast_nat x.val, ZMod.natCast_zmod_val x] }

private theorem fixedBy_sr_empty {V : Type*} (G : SimpleGraph V) {N : ℕ}
    (i : ZMod N) (hx : ∃ x : ZMod N, i - x = x + 1) :
    IsEmpty (MulAction.fixedBy (ClosedNWalk G N) (DihedralGroup.sr i)) := by
  rcases hx with ⟨x, hx⟩
  refine ⟨fun ⟨f, hf⟩ ↦ ?_⟩
  have hfix : f.vert (i - x) = f.vert x := congrArg (fun w : ClosedNWalk G N ↦ w.vert x) hf
  have hadj := f.adj x
  rw [← hx, hfix] at hadj
  exact (G.loopless.irrefl (f.vert x)) hadj

private def fixedByConjEquiv {G X : Type*} [Group G] [MulAction G X] (g h : G) :
    MulAction.fixedBy X (h⁻¹ * g * h) ≃ MulAction.fixedBy X g where
  toFun x := ⟨h • x.1, (MulAction.mem_fixedBy).mpr <| by
    have hx := (MulAction.mem_fixedBy).mp x.2
    calc g • (h • x.1) = h • ((h⁻¹ * g * h) • x.1) := by simp [mul_smul]
      _ = h • x.1 := by rw [hx]⟩
  invFun y := ⟨h⁻¹ • y.1, (MulAction.mem_fixedBy).mpr <| by
    have hy := (MulAction.mem_fixedBy).mp y.2
    calc (h⁻¹ * g * h) • (h⁻¹ • y.1) = h⁻¹ • (g • y.1) := by simp [mul_smul]
      _ = h⁻¹ • y.1 := by rw [hy]⟩
  left_inv x := Subtype.ext (inv_smul_smul h x.1)
  right_inv y := Subtype.ext (smul_inv_smul h y.1)

private noncomputable def fixedByZeroSrEquivOpenWalk {V : Type*}
    (G : SimpleGraph V) {m : ℕ} (hm : 1 ≤ m) :
    MulAction.fixedBy (ClosedNWalk G (2 * m)) (DihedralGroup.sr (0 : ZMod (2 * m))) ≃
      Σ u : V, Σ v : V, { p : G.Walk u v // p.length = m } := by
  have : NeZero (2 * m) := ⟨by omega⟩
  let toF : MulAction.fixedBy (ClosedNWalk G (2 * m)) (DihedralGroup.sr (0 : ZMod (2 * m))) →
      (Σ u : V, Σ v : V, { p : G.Walk u v // p.length = m }) := fun ⟨f, _⟩ ↦
    have hadj : ∀ j < m, G.Adj (f.vert (j : ZMod (2 * m)))
        (f.vert ((j + 1 : ℕ) : ZMod (2 * m))) := fun j _ ↦ by
      simpa [Nat.cast_add, Nat.cast_one] using f.adj (j : ZMod (2 * m))
    ⟨f.vert ((0 : ℕ) : ZMod (2 * m)), f.vert (m : ZMod (2 * m)),
      walkOfVerts (fun j ↦ f.vert j) m hadj, length_walkOfVerts _ m hadj⟩
  let buildVert : ∀ {u v : V} (p : G.Walk u v), ZMod (2 * m) → V :=
    fun p x ↦ if x.val ≤ m then p.getVert x.val else p.getVert (2 * m - x.val)
  have hbuild_adj : ∀ {u v : V} (p : G.Walk u v) (hp : p.length = m) (x : ZMod (2 * m)),
      G.Adj (buildVert p x) (buildVert p (x + 1)) := by
    intro u v p hp x
    have ht : x.val < 2 * m := ZMod.val_lt x
    dsimp [buildVert]; rw [zmod_add_one_val]
    by_cases htm : x.val < m
    · simp only [Nat.le_of_lt htm, ↓reduceIte, show x.val + 1 ≠ 2 * m by omega,
        Nat.succ_le_of_lt htm]
      exact p.adj_getVert_succ (by omega)
    · by_cases hteq : x.val = m
      · rw [hteq]
        rcases eq_or_ne m 1 with rfl | hm2
        · simp only [Nat.one_add, Nat.mul_one, ↓reduceIte, Nat.zero_le, Nat.le_refl]
          simpa using G.adj_symm (p.adj_getVert_succ (show 0 < p.length by omega))
        · simp only [le_refl, ↓reduceIte, show m + 1 ≠ 2 * m by omega, show ¬ m + 1 ≤ m by omega,
            show 2 * m - (m + 1) = m - 1 by omega]
          have hadj := p.adj_getVert_succ (show m - 1 < p.length by omega)
          rw [show m - 1 + 1 = m by omega] at hadj
          exact G.adj_symm hadj
      · by_cases htlast : x.val + 1 = 2 * m
        · simp only [show ¬ x.val ≤ m by omega, ↓reduceIte, htlast, Nat.zero_le,
            show 2 * m - x.val = 1 by omega]
          simpa using G.adj_symm (p.adj_getVert_succ (show 0 < p.length by omega))
        · simp only [show ¬ x.val ≤ m by omega, ↓reduceIte, htlast,
            show ¬ x.val + 1 ≤ m by omega, show 2 * m - x.val = 2 * m - (x.val + 1) + 1 by omega]
          exact G.adj_symm (p.adj_getVert_succ (by omega))
  refine Equiv.ofBijective toF ⟨?_, ?_⟩
  · rintro ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩ heq
    have hfix : ∀ (f : ClosedNWalk G (2 * m)),
        f ∈ MulAction.fixedBy (ClosedNWalk G (2 * m)) (DihedralGroup.sr (0 : ZMod (2 * m))) →
        ∀ x : ZMod (2 * m), f.vert (-x) = f.vert x := fun f hf x ↦ by
      have h0 := congrArg (fun w : ClosedNWalk G (2 * m) ↦ w.vert x) ((MulAction.mem_fixedBy).mp hf)
      change f.vert (0 - x) = f.vert x at h0
      simpa [zero_sub] using h0
    have hwalk_eq : ∀ j ≤ m, f₁.vert (j : ZMod (2 * m)) = f₂.vert (j : ZMod (2 * m)) := by
      intro j hj
      have hget : ∀ (z₁ z₂ : Σ u : V, Σ v : V, { p : G.Walk u v // p.length = m }),
          z₁ = z₂ → z₁.2.2.1.getVert j = z₂.2.2.1.getVert j := by
        rintro z₁ _ rfl; rfl
      simpa [toF, getVert_walkOfVerts _ m _ j hj] using hget _ _ heq
    refine Subtype.ext (ClosedNWalk.ext fun x ↦ ?_)
    have hxlt : x.val < 2 * m := ZMod.val_lt x
    by_cases hxm : x.val ≤ m
    · rw [← ZMod.natCast_zmod_val x]; exact hwalk_eq x.val hxm
    · have : NeZero x := ⟨by intro hx0; subst hx0; simp at hxm⟩
      rw [← hfix f₁ hf₁ x, ← hfix f₂ hf₂ x, ← ZMod.natCast_zmod_val (-x), ZMod.val_neg_of_ne_zero x]
      exact hwalk_eq (2 * m - x.val) (by omega)
  · rintro ⟨u, v, p, hp⟩
    let f : ClosedNWalk G (2 * m) := { vert := buildVert p, adj := hbuild_adj p hp }
    have hfix : DihedralGroup.sr (0 : ZMod (2 * m)) • f = f := ClosedNWalk.ext fun x ↦ by
      change buildVert p (0 - x) = buildVert p x; rw [zero_sub]
      by_cases hx0 : x = 0
      · subst hx0; simp
      · have : NeZero x := ⟨hx0⟩
        have hxlt := ZMod.val_lt x
        dsimp [buildVert]; rw [ZMod.val_neg_of_ne_zero x]
        split_ifs with h1 h2
        · rw [show 2 * m - x.val = m by omega, show x.val = m by omega]
        · rfl
        · rw [show 2 * m - (2 * m - x.val) = x.val by omega]
        · omega
    refine ⟨⟨f, (MulAction.mem_fixedBy).mpr hfix⟩, ?_⟩
    have hf0 : f.vert ((0 : ℕ) : ZMod (2 * m)) = u := by simp [f, buildVert, p.getVert_zero]
    have hfm : f.vert (m : ZMod (2 * m)) = v := by
      dsimp [f, buildVert]
      rw [ZMod.val_cast_of_lt (by omega : m < 2 * m),
        ite_eq_left_iff.mpr fun h ↦ absurd (le_refl m) h, ← hp, p.getVert_length]
    have hadj : ∀ j < m, G.Adj (f.vert (j : ZMod (2 * m)))
        (f.vert ((j + 1 : ℕ) : ZMod (2 * m))) := fun j _ ↦ by
      simpa [Nat.cast_add, Nat.cast_one] using f.adj (j : ZMod (2 * m))
    have hw₀ : (walkOfVerts (fun j ↦ f.vert j) m hadj).copy hf0 hfm = p := by
      refine SimpleGraph.Walk.ext_getVert_le_length (by simp [length_walkOfVerts, hp]) fun j hj ↦ ?_
      have hj' : j ≤ m := by simpa [length_walkOfVerts] using hj
      rw [SimpleGraph.Walk.getVert_copy, getVert_walkOfVerts _ m hadj j hj']
      simp [f, buildVert, ZMod.val_cast_of_lt (by omega : j < 2 * m), hj']
    have hfin : ∀ {u' v' : V} (hu : u' = u) (hv : v' = v) (q : G.Walk u' v')
        (hq : q.length = m) (hqp : q.copy hu hv = p),
        (⟨u', v', ⟨q, hq⟩⟩ : Σ a : V, Σ b : V, { r : G.Walk a b // r.length = m }) =
          ⟨u, v, ⟨p, hp⟩⟩ := by
      intro _ _ hu hv q _ hqp; subst hu hv hqp; rfl
    exact hfin hf0 hfm _ (length_walkOfVerts _ m hadj) hw₀

private lemma sum_range_two_mul (f : ℕ → ℤ) (m : ℕ) :
    ∑ k ∈ Finset.range (2 * m), f k = ∑ a ∈ Finset.range m, (f (2 * a) + f (2 * a + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, ih]; ring

/-- Theorem 2.5 (`\label{thm:burnside}`, Harary–Schwenk 1979): for any simple graph $\Gamma$ and
integer $N \ge 3$,
$\sum_{d \mid N} \varphi(N / d) \mathrm{tr}(A(\Gamma)^d)$ is congruent modulo $2N$ to $0$
if $N$ is odd, and to $-\frac{N}{2} \mathbf{1}^\top A(\Gamma)^{N/2} \mathbf{1}$ if $N$ is
even. -/
theorem burnside_trace_congruence {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {N : ℕ} (hN : 3 ≤ N) :
    ∑ d ∈ N.divisors, (Nat.totient (N / d) : ℤ) * (((G.toDigraph.adjMatrix ℤ) ^ d).trace) ≡
      (if Odd N then 0
        else -((N / 2 : ℕ) : ℤ) * walkSum (G.toDigraph.adjMatrix ℤ) (N / 2))
      [ZMOD 2 * (N : ℤ)] := by
  classical
  have : NeZero N := ⟨by omega⟩
  have hburn :
      (∑ g : DihedralGroup N,
        Fintype.card (MulAction.fixedBy (ClosedNWalk G N) g) : ℤ) ≡ 0 [ZMOD 2 * (N : ℤ)] := by
    rw [Int.modEq_zero_iff_dvd]
    norm_cast
    rw [MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group, DihedralGroup.card]
    exact dvd_mul_left (2 * N) _
  have sum_zmod : ∀ {n : ℕ} [NeZero n] (φ : ZMod n → ℤ),
      (∑ i : ZMod n, φ i) = ∑ k ∈ Finset.range n, φ (k : ZMod n) := by
    intro n hn φ
    rcases Nat.exists_eq_succ_of_ne_zero hn.out with ⟨m, rfl⟩
    rw [← Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ φ (k : ZMod (m + 1)))]
    refine sum_congr rfl fun i _ ↦ ?_
    exact congrArg φ (ZMod.natCast_zmod_val (i : ZMod (m + 1))).symm
  have hrot :
      (∑ i : ZMod N,
        (Fintype.card (MulAction.fixedBy (ClosedNWalk G N) (DihedralGroup.r i)) : ℤ)) =
        ∑ d ∈ N.divisors,
          (Nat.totient (N / d) : ℤ) * (((G.toDigraph.adjMatrix ℤ) ^ d).trace) := by
    rw [sum_zmod, ← Finset.sum_fiberwise_of_maps_to (g := fun k ↦ Nat.gcd k N)
      (fun k _ ↦ Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right k N, by omega⟩)]
    refine sum_congr rfl fun d hd ↦ ?_
    have hd_dvd : d ∣ N := Nat.dvd_of_mem_divisors hd
    have hd_pos : 1 ≤ d := Nat.pos_of_mem_divisors hd
    have hconst : ∀ k ∈ (Finset.range N).filter (fun k ↦ Nat.gcd k N = d),
        (Fintype.card (MulAction.fixedBy (ClosedNWalk G N)
          (DihedralGroup.r (k : ZMod N))) : ℤ) = ((G.toDigraph.adjMatrix ℤ) ^ d).trace := by
      intro k hk
      rw [mem_filter, mem_range] at hk
      let _ : NeZero d := ⟨by omega⟩
      rw [← card_closedNWalk_eq_trace G hd_pos]
      exact congrArg Nat.cast (Fintype.card_congr (fixedByRotationEquiv G (by omega) hd_dvd
        (k : ZMod N) (by rw [ZMod.val_cast_of_lt hk.1]; exact hk.2)))
    have htot : ((Finset.range N).filter (fun k ↦ Nat.gcd k N = d)).card = Nat.totient (N / d) := by
      rw [Nat.totient_div_of_dvd hd_dvd]; congr 1; ext k; simp [Nat.gcd_comm]
    rw [sum_congr rfl hconst, sum_const, nsmul_eq_mul, htot]
  have hsplit :
      (∑ g : DihedralGroup N, (Fintype.card (MulAction.fixedBy (ClosedNWalk G N) g) : ℤ)) =
        (∑ i : ZMod N,
          (Fintype.card (MulAction.fixedBy (ClosedNWalk G N) (DihedralGroup.r i)) : ℤ)) +
        ∑ i : ZMod N,
          (Fintype.card (MulAction.fixedBy (ClosedNWalk G N) (DihedralGroup.sr i)) : ℤ) := by
    rw [Fintype.sum_equiv DihedralGroup.equivSum _
      (fun s ↦ match s with
        | .inl i => (Fintype.card (MulAction.fixedBy (ClosedNWalk G N) (DihedralGroup.r i)) : ℤ)
        | .inr i => (Fintype.card (MulAction.fixedBy (ClosedNWalk G N) (DihedralGroup.sr i)) : ℤ))
      (fun g ↦ by cases g <;> rfl), Fintype.sum_sum_type]
  rw [hsplit, hrot] at hburn
  by_cases hodd : Odd N
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hodd h]
    have hsr : (∑ i : ZMod N,
        (Fintype.card (MulAction.fixedBy (ClosedNWalk G N) (DihedralGroup.sr i)) : ℤ)) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rcases (ZMod.isUnit_iff_coprime 2 N).mpr
        (Nat.prime_two.coprime_iff_not_dvd.mpr hodd.not_two_dvd_nat) with ⟨u, hu⟩
      rw [Nat.cast_ofNat] at hu
      have hemp := fixedBy_sr_empty G i ⟨u⁻¹ * (i - 1), by
        have h2x : (2 : ZMod N) * (↑u⁻¹ * (i - 1)) = i - 1 := by
          rw [← hu, ← mul_assoc]; simp
        linear_combination -h2x⟩
      rw [@Fintype.card_eq_zero _ _ hemp]; rfl
    rwa [hsr, add_zero] at hburn
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hodd]
    rcases Nat.not_odd_iff_even.mp hodd with ⟨m, hm⟩
    obtain rfl : N = 2 * m := by omega
    have hm1 : 1 ≤ m := by omega
    rw [show 2 * m / 2 = m by omega]
    have hwalk :
        (Fintype.card (Σ u : V, Σ v : V, { p : G.Walk u v // p.length = m }) : ℤ) =
          walkSum (G.toDigraph.adjMatrix ℤ) m := by
      rw [walkSum_eq_sum, Fintype.card_sigma, Nat.cast_sum]
      refine sum_congr rfl fun u _ ↦ ?_
      rw [Fintype.card_sigma, Nat.cast_sum]
      exact sum_congr rfl fun v _ ↦ (adjMatrix_pow_apply_card_walk G m u v).symm
    have hsr :
        (∑ i : ZMod (2 * m),
          (Fintype.card (MulAction.fixedBy (ClosedNWalk G (2 * m)) (DihedralGroup.sr i)) : ℤ)) =
          (m : ℤ) * walkSum (G.toDigraph.adjMatrix ℤ) m := by
      rw [sum_zmod, sum_range_two_mul, Finset.sum_add_distrib]
      have hodd_sr :
          (∑ a ∈ Finset.range m,
            (Fintype.card (MulAction.fixedBy (ClosedNWalk G (2 * m))
              (DihedralGroup.sr ((2 * a + 1 : ℕ) : ZMod (2 * m)))) : ℤ)) = 0 := by
        refine Finset.sum_eq_zero fun a _ ↦ ?_
        have hemp := fixedBy_sr_empty G ((2 * a + 1 : ℕ) : ZMod (2 * m)) ⟨(a : ZMod (2 * m)), by
          push_cast; ring⟩
        rw [@Fintype.card_eq_zero _ _ hemp]; rfl
      have heven_sr :
          (∑ a ∈ Finset.range m,
            (Fintype.card (MulAction.fixedBy (ClosedNWalk G (2 * m))
              (DihedralGroup.sr ((2 * a : ℕ) : ZMod (2 * m)))) : ℤ)) =
            (m : ℤ) * walkSum (G.toDigraph.adjMatrix ℤ) m := by
        have hconst : ∀ a ∈ Finset.range m,
            (Fintype.card (MulAction.fixedBy (ClosedNWalk G (2 * m))
              (DihedralGroup.sr ((2 * a : ℕ) : ZMod (2 * m)))) : ℤ) =
              walkSum (G.toDigraph.adjMatrix ℤ) m := fun a _ ↦ by
          rw [← hwalk]
          have e1 := fixedByConjEquiv (X := ClosedNWalk G (2 * m))
            (DihedralGroup.sr 0) (DihedralGroup.r (a : ZMod (2 * m)))
          rw [show (DihedralGroup.r (a : ZMod (2 * m)))⁻¹ * DihedralGroup.sr 0 *
            DihedralGroup.r (a : ZMod (2 * m)) =
            DihedralGroup.sr ((2 * a : ℕ) : ZMod (2 * m)) by
              rw [DihedralGroup.inv_r, DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r]
              congr 1; push_cast; ring] at e1
          exact congrArg Nat.cast (Fintype.card_congr (e1.trans (fixedByZeroSrEquivOpenWalk G hm1)))
        rw [sum_congr rfl hconst, sum_const, card_range, nsmul_eq_mul]
      rw [heven_sr, hodd_sr, add_zero]
    rw [hsr] at hburn
    simpa [sub_eq_add_neg] using
      hburn.sub (Int.ModEq.refl ((m : ℤ) * walkSum (G.toDigraph.adjMatrix ℤ) m))

/-! ### Proposition 4.2 (`pro:trace:k_not_equal_n`): Cycle Graph Closed-Walk Traces -/

/-- Signed cumulative position after $j$ Boolean $\pm 1$ steps starting from $v$. -/
def prefixStepSum {k : ℕ} {α : Type*} [AddCommMonoid α] [One α] [Neg α]
    (v : α) (b : Fin k → Bool) (j : ℕ) : α :=
  v + ∑ i : Fin k, if (i : ℕ) < j then (if b i then 1 else -1) else 0

/-- Definitional equation for `prefixStepSum`. -/
theorem prefixStepSum_def {k : ℕ} {α : Type*} [AddCommMonoid α] [One α] [Neg α]
    (v : α) (b : Fin k → Bool) (j : ℕ) :
    prefixStepSum v b j =
      v + ∑ i : Fin k, if (i : ℕ) < j then (if b i then 1 else -1) else 0 := by
  rfl

/-- At step $0$, `prefixStepSum v b 0` equals $v$. -/
theorem prefixStepSum_zero {k : ℕ} {α : Type*} [AddCommMonoid α] [One α] [Neg α]
    (v : α) (b : Fin k → Bool) : prefixStepSum v b 0 = v := by
  simp [prefixStepSum]

/-- Recurrence relating step $j + 1$ and step $j$ of `prefixStepSum`. -/
theorem prefixStepSum_succ {k : ℕ} {α : Type*} [AddCommMonoid α] [One α] [Neg α]
    (v : α) (b : Fin k → Bool) (j : Fin k) :
    prefixStepSum v b (j.1 + 1) = prefixStepSum v b j.1 + (if b j then 1 else -1) := by
  dsimp [prefixStepSum]
  rw [add_assoc]
  congr 1
  conv_rhs => rw [show (if b j then (1 : α) else -1) =
    ∑ i : Fin k, if i = j then (if b j then 1 else -1) else 0 by simp, ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rcases lt_trichotomy (i : ℕ) j.1 with hij | hij | hij
  · simp [hij, show (i : ℕ) < j.1 + 1 by omega, show i ≠ j from fun h ↦ by subst h; omega]
  · obtain rfl : i = j := Fin.ext hij; simp
  · simp [show ¬ (i : ℕ) < j.1 by omega, show ¬ (i : ℕ) < j.1 + 1 by omega,
      show i ≠ j from fun h ↦ by subst h; omega]

/-- Total displacement after all $k$ steps of `prefixStepSum`. -/
theorem prefixStepSum_end {k : ℕ} {α : Type*} [Ring α] (v : α) (b : Fin k → Bool) :
    prefixStepSum v b k =
      v + ((((Finset.univ.filter fun i : Fin k ↦ b i).card : ℤ) * 2 - (k : ℤ) : ℤ) : α) := by
  dsimp [prefixStepSum]; congr 1
  have hlt : ∀ i : Fin k, (if (i : ℕ) < k then (if b i then (1 : α) else -1) else 0) =
      ((if b i then (1 : ℤ) else -1 : ℤ) : α) := fun i ↦ by
    rw [ite_eq_left_iff.mpr fun h ↦ absurd i.isLt h]; cases b i <;> simp
  simp_rw [hlt, ← Int.cast_sum]
  congr 1
  simp_rw [show ∀ i : Fin k, (if b i then (1 : ℤ) else -1) = (if b i then 2 else 0) - 1 from
    fun i ↦ by cases b i <;> decide, sum_sub_distrib, sum_const, card_fin, nsmul_eq_mul,
    mul_one, ← sum_filter, sum_const, nsmul_eq_mul]

/-- Integer specialization of `prefixStepSum_end`. -/
theorem prefixStepSum_end_int {k : ℕ} (v : ℤ) (b : Fin k → Bool) :
    prefixStepSum v b k =
      v + (((Finset.univ.filter fun i : Fin k ↦ b i).card : ℤ) * 2 - (k : ℤ)) := by
  simpa using prefixStepSum_end (α := ℤ) v b

private lemma cycleGraph_adj_zmod {n : ℕ} (hn : 3 ≤ n) (u v : Fin n) :
    (SimpleGraph.cycleGraph n).Adj u v ↔
      ((v : ℕ) : ZMod n) = ((u : ℕ) : ZMod n) + 1 ∨
        ((v : ℕ) : ZMod n) = ((u : ℕ) : ZMod n) - 1 := by
  have : NeZero n := ⟨by omega⟩
  have hlt : ∀ a b : Fin n, (a - b).val = 1 ↔ ((a : ℕ) : ZMod n) = ((b : ℕ) : ZMod n) + 1 := by
    intro a b
    have ha := a.isLt; have hb := b.isLt
    rw [Fin.val_sub]
    constructor
    · intro h
      rcases le_or_gt (b : ℕ) (a : ℕ) with hle | hlt'
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h
        simp [show (a : ℕ) = (b : ℕ) + 1 by omega]
      · rw [Nat.mod_eq_of_lt (by omega)] at h
        have h0 : (((b : ℕ) + 1 : ℕ) : ZMod n) = 0 := by
          rw [show (b : ℕ) + 1 = n by omega, ZMod.natCast_self]
        push_cast at h0; rw [show (a : ℕ) = 0 by omega]; simpa using h0.symm
    · intro h
      have hv := congrArg ZMod.val h
      rw [ZMod.val_cast_of_lt ha, ZMod.val_add, ZMod.val_cast_of_lt hb,
        ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega : 1 < n)] at hv
      rcases lt_or_ge ((b : ℕ) + 1) n with h1 | h1
      · rw [Nat.mod_eq_of_lt h1] at hv
        rw [show n - (b : ℕ) + (a : ℕ) = n + 1 by omega, Nat.add_mod_left,
          Nat.mod_eq_of_lt (by omega)]
      · rw [show (b : ℕ) + 1 = n by omega, Nat.mod_self] at hv
        rw [show n - (b : ℕ) + (a : ℕ) = 1 by omega, Nat.mod_eq_of_lt (by omega)]
  rw [SimpleGraph.cycleGraph_adj', hlt, hlt]
  constructor <;> rintro (h | h) <;> [right; left; right; left] <;>
    (try exact h) <;> linear_combination -h

private lemma zmod_one_ne_neg_one {n : ℕ} (hn : 3 ≤ n) : (1 : ZMod n) ≠ -1 := by
  have : NeZero n := ⟨by omega⟩
  intro h
  have h2 : (2 : ZMod n).val = (0 : ZMod n).val := by
    rw [show (2 : ZMod n) = 0 by linear_combination h]
  rw [ZMod.val_zero, show (2 : ZMod n) = ((2 : ℕ) : ZMod n) by norm_num,
    ZMod.val_cast_of_lt (by omega : 2 < n)] at h2
  omega

private lemma cycleWalk_getVert_eq {n k : ℕ} (hn : 3 ≤ n) {v u : Fin n}
    (p : (SimpleGraph.cycleGraph n).Walk v u) (hp : p.length = k) :
    let b : Fin k → Bool := fun i ↦
      decide (((p.getVert (i.1 + 1) : ℕ) : ZMod n) = ((p.getVert i.1 : ℕ) : ZMod n) + 1)
    ∀ j ≤ k, ((p.getVert j : ℕ) : ZMod n) = prefixStepSum ((v : ℕ) : ZMod n) b j := by
  intro b j hj
  induction j with
  | zero => simp [p.getVert_zero, prefixStepSum_zero]
  | succ j ih =>
      have hjlt : j < k := by omega
      have hadj := (cycleGraph_adj_zmod hn _ _).mp (p.adj_getVert_succ (by omega : j < p.length))
      rw [prefixStepSum_succ _ b ⟨j, hjlt⟩, ← ih (by omega)]
      rcases hadj with hinc | hdec
      · have hb1 : b ⟨j, hjlt⟩ = true := decide_eq_true hinc
        simp only [hb1, ↓reduceIte]
        exact hinc
      · have hne : ((p.getVert (j + 1) : ℕ) : ZMod n) ≠ ((p.getVert j : ℕ) : ZMod n) + 1 := by
          rw [hdec]; intro h; exact zmod_one_ne_neg_one hn (by linear_combination -h)
        have hb0 : b ⟨j, hjlt⟩ = false := decide_eq_false hne
        simp only [hb0, Bool.false_eq_true, ↓reduceIte, ← sub_eq_add_neg]
        exact hdec

private noncomputable def cycleClosedWalkEquiv {n : ℕ} (hn : 3 ≤ n) (k : ℕ) :
    (Σ v : Fin n, { p : (SimpleGraph.cycleGraph n).Walk v v // p.length = k }) ≃
      Fin n × { b : Fin k → Bool //
        (((Finset.univ.filter fun i : Fin k ↦ b i).card : ℤ) * 2 - (k : ℤ) : ZMod n) = 0 } := by
  have : NeZero n := ⟨by omega⟩
  let toF : (Σ v : Fin n, { p : (SimpleGraph.cycleGraph n).Walk v v // p.length = k }) →
      Fin n × { b : Fin k → Bool //
        (((Finset.univ.filter fun i : Fin k ↦ b i).card : ℤ) * 2 - (k : ℤ) : ZMod n) = 0 } :=
    fun ⟨v, p, hp⟩ ↦
      let b : Fin k → Bool := fun i ↦
        decide (((p.getVert (i.1 + 1) : ℕ) : ZMod n) = ((p.getVert i.1 : ℕ) : ZMod n) + 1)
      ⟨v, ⟨b, by
        have hv := cycleWalk_getVert_eq hn p hp k (le_refl k)
        rw [show p.getVert k = v by rw [← hp, p.getVert_length]] at hv
        change ((v : ℕ) : ZMod n) = prefixStepSum ((v : ℕ) : ZMod n) b k at hv
        rw [prefixStepSum_end] at hv
        push_cast at hv ⊢
        linear_combination -hv⟩⟩
  let seqFin : Fin n → (Fin k → Bool) → ℕ → Fin n := fun v b j ↦
    ⟨(prefixStepSum ((v : ℕ) : ZMod n) b j).val, ZMod.val_lt _⟩
  have hseq_zmod : ∀ v b j, ((seqFin v b j : ℕ) : ZMod n) = prefixStepSum ((v : ℕ) : ZMod n) b j :=
    fun _ _ _ ↦ ZMod.natCast_zmod_val _
  have hseq_adj : ∀ v b, ∀ j < k,
      (SimpleGraph.cycleGraph n).Adj (seqFin v b j) (seqFin v b (j + 1)) := fun v b j hj ↦ by
    rw [cycleGraph_adj_zmod hn, hseq_zmod, hseq_zmod, prefixStepSum_succ _ b ⟨j, hj⟩]
    cases b ⟨j, hj⟩ <;> [right; left] <;> simp [sub_eq_add_neg]
  let invF : Fin n × { b : Fin k → Bool //
        (((Finset.univ.filter fun i : Fin k ↦ b i).card : ℤ) * 2 - (k : ℤ) : ZMod n) = 0 } →
      (Σ v : Fin n, { p : (SimpleGraph.cycleGraph n).Walk v v // p.length = k }) :=
    fun ⟨v, ⟨b, hb⟩⟩ ↦
      have hv0 : seqFin v b 0 = v := Fin.ext (by
        dsimp [seqFin]; rw [prefixStepSum_zero, ZMod.val_cast_of_lt v.isLt])
      have hvk : seqFin v b k = v := Fin.ext (by
        dsimp [seqFin]
        have hb' : (((Finset.univ.filter fun i : Fin k ↦ b i).card : ℤ) * 2 - (k : ℤ) : ZMod n) =
          0 := hb
        push_cast at hb'
        have hsum : prefixStepSum ((v : ℕ) : ZMod n) b k = ((v : ℕ) : ZMod n) := by
          rw [prefixStepSum_end]; push_cast; rw [hb', add_zero]
        rw [hsum, ZMod.val_cast_of_lt v.isLt])
      ⟨v, (walkOfVerts (seqFin v b) k (hseq_adj v b)).copy hv0 hvk, by simp [length_walkOfVerts]⟩
  refine ⟨toF, invF, fun ⟨v, p, hp⟩ ↦ ?_, fun ⟨v, b, hb⟩ ↦ ?_⟩
  · dsimp [toF, invF]; congr 1; apply Subtype.ext
    refine SimpleGraph.Walk.ext_getVert_le_length (by simp [length_walkOfVerts, hp]) fun j hj ↦ ?_
    have hj' : j ≤ k := by simpa [length_walkOfVerts] using hj
    rw [SimpleGraph.Walk.getVert_copy, getVert_walkOfVerts _ k _ j hj']
    exact Fin.ext (by
      dsimp [seqFin]
      rw [← cycleWalk_getVert_eq hn p hp j hj', ZMod.val_cast_of_lt (p.getVert j).isLt])
  · dsimp [invF, toF]; congr 1; apply Subtype.ext; ext i
    change decide (((((walkOfVerts (seqFin v b) k (hseq_adj v b)).copy _ _).getVert (i.1 + 1) : ℕ) :
      ZMod n) = ((((walkOfVerts (seqFin v b) k (hseq_adj v b)).copy _ _).getVert i.1 : ℕ) :
      ZMod n) + 1) = b i
    rw [SimpleGraph.Walk.getVert_copy, getVert_walkOfVerts _ k _ (i.1 + 1) (by omega),
      SimpleGraph.Walk.getVert_copy, getVert_walkOfVerts _ k _ i.1 (by omega),
      hseq_zmod, hseq_zmod, prefixStepSum_succ]
    cases hbi : b i
    · simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not]
      intro h; exact zmod_one_ne_neg_one hn (by linear_combination -h)
    · simp

/-- Number of Boolean vectors of length $k$ having exactly $m$ `true` entries is $\binom{k}{m}$. -/
theorem card_bool_fun_filter_card {k m : ℕ} (_hm : m ≤ k) :
    Fintype.card { b : Fin k → Bool // (Finset.univ.filter fun i : Fin k ↦ b i).card = m } =
      k.choose m := by
  classical
  let e : { b : Fin k → Bool // (Finset.univ.filter fun i : Fin k ↦ b i).card = m } ≃
      (Finset.univ : Finset (Fin k)).powersetCard m :=
    ⟨fun ⟨b, hb⟩ ↦
      ⟨Finset.univ.filter fun i ↦ b i, Finset.mem_powersetCard.mpr ⟨subset_univ _, hb⟩⟩,
     fun ⟨s, hs⟩ ↦ ⟨fun i ↦ decide (i ∈ s), by
       simpa [show (Finset.univ.filter fun i : Fin k ↦ decide (i ∈ s)) = s by ext i; simp] using
         (Finset.mem_powersetCard.mp hs).2⟩,
     fun ⟨_, _⟩ ↦ by ext i; simp, fun ⟨_, _⟩ ↦ by ext i; simp⟩
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard, Finset.card_fin]

/-- Proposition 4.2 (`\label{pro:trace:k_not_equal_n}`, `paper.tex:567-588`): closed walk trace
of $A(C_n)^k$ for $n \ge 3$ and $1 \le k \le n + 1$. -/
theorem trace_cycleGraph_pow {n k : ℕ} (hn : 3 ≤ n) (hk : k ∈ Icc 1 (n + 1)) :
    (((SimpleGraph.cycleGraph n).toDigraph.adjMatrix ℤ) ^ k).trace =
      if k ≠ n ∧ Odd k then 0
      else if k ≠ n ∧ Even k then (n : ℤ) * (k.choose (k / 2) : ℤ)
      else if k = n ∧ Odd n then 2 * (n : ℤ)
      else (n : ℤ) * (n.choose (n / 2) : ℤ) + 2 * (n : ℤ) := by
  classical
  rw [mem_Icc] at hk
  rw [trace_adjMatrix_pow_eq_sum_card_closed_walk, ← Nat.cast_sum, ← Fintype.card_sigma,
    Fintype.card_congr (cycleClosedWalkEquiv hn k), Fintype.card_prod, Fintype.card_fin]
  have hp_iff : ∀ b : Fin k → Bool,
      (((Finset.univ.filter fun i : Fin k ↦ b i).card : ℤ) * 2 - (k : ℤ) : ZMod n) = 0 ↔
        (Even k ∧ (Finset.univ.filter fun i : Fin k ↦ b i).card = k / 2) ∨
          (k = n ∧ ((Finset.univ.filter fun i : Fin k ↦ b i).card = 0 ∨
            (Finset.univ.filter fun i : Fin k ↦ b i).card = n)) := by
    intro b
    set m := (Finset.univ.filter fun i : Fin k ↦ b i).card
    have hm_le : m ≤ k := (Finset.card_filter_le _ _).trans (by simp)
    have hmod : (((m : ℤ) * 2 - (k : ℤ) : ℤ) : ZMod n) =
        ((m : ℤ) : ZMod n) * 2 - ((k : ℤ) : ZMod n) := by push_cast; rfl
    rw [← hmod, ZMod.intCast_zmod_eq_zero_iff_dvd]
    constructor
    · rintro ⟨q, hq⟩
      have hq1 : q = -1 ∨ q = 0 ∨ q = 1 := by
        have hlt : -1 ≤ q := by
          by_contra hlt
          have : q ≤ -2 := by omega
          nlinarith
        have hgt : q ≤ 1 := by
          by_contra hgt
          have : 2 ≤ q := by omega
          nlinarith
        omega
      rcases hq1 with rfl | rfl | rfl
      · right; exact ⟨by omega, Or.inl (by omega)⟩
      · left; exact ⟨⟨m, by omega⟩, by omega⟩
      · right; exact ⟨by omega, Or.inr (by omega)⟩
    · rintro (⟨⟨t, ht⟩, hmt⟩ | ⟨rfl, hm0 | hmn⟩)
      · exact ⟨0, by omega⟩
      · exact ⟨-1, by omega⟩
      · exact ⟨1, by omega⟩
  have hsplit := Fintype.card_subtype_or_disjoint
    (fun b : Fin k → Bool ↦ Even k ∧ (Finset.univ.filter fun i : Fin k ↦ b i).card = k / 2)
    (fun b : Fin k → Bool ↦ k = n ∧ ((Finset.univ.filter fun i : Fin k ↦ b i).card = 0 ∨
      (Finset.univ.filter fun i : Fin k ↦ b i).card = n))
    (fun _ hP hQ b hb ↦ by
      rcases hP b hb with ⟨_, hm1⟩
      rcases hQ b hb with ⟨_, h0 | hn0⟩ <;> omega)
  have h1 : Fintype.card { b : Fin k → Bool //
      Even k ∧ (Finset.univ.filter fun i : Fin k ↦ b i).card = k / 2 } =
      if Even k then k.choose (k / 2) else 0 := by
    by_cases hev : Even k
    · simp [hev, card_bool_fun_filter_card (Nat.div_le_self k 2)]
    · simp [hev]
  have h2 : Fintype.card { b : Fin k → Bool //
      k = n ∧ ((Finset.univ.filter fun i : Fin k ↦ b i).card = 0 ∨
        (Finset.univ.filter fun i : Fin k ↦ b i).card = n) } =
      if k = n then 2 else 0 := by
    by_cases hkn : k = n
    · subst hkn; simp only [true_and, ↓reduceIte]
      have hdisj := Fintype.card_subtype_or_disjoint
        (fun b : Fin k → Bool ↦ (Finset.univ.filter fun i : Fin k ↦ b i).card = 0)
        (fun b : Fin k → Bool ↦ (Finset.univ.filter fun i : Fin k ↦ b i).card = k)
        (fun _ hP hQ b hb ↦ by have h1 := hP b hb; have h2 := hQ b hb; omega)
      rw [hdisj, card_bool_fun_filter_card (Nat.zero_le k), card_bool_fun_filter_card (le_refl k),
        Nat.choose_zero_right, Nat.choose_self]
    · simp [hkn]
  rw [Fintype.card_congr (Equiv.subtypeEquivRight hp_iff), hsplit, h1, h2]
  push_cast
  by_cases hkn : k = n <;> by_cases hodd : Odd k
  · subst hkn; simp [hodd, Nat.not_even_iff_odd.mpr hodd]; ring
  · subst hkn; simp [hodd, Nat.not_odd_iff_even.mp hodd]; ring
  · simp [hkn, hodd, Nat.not_even_iff_odd.mpr hodd]
  · simp [hkn, hodd, Nat.not_odd_iff_even.mp hodd]
end Papers.arxiv_2511_08333
