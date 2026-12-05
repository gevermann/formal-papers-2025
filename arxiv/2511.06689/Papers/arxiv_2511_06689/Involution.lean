module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudip Bera, "A combinatorial proof of the
   trace Cayley-Hamilton theorem", arXiv:2511.06689, https://arxiv.org/abs/2511.06689. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_06689.Defs

/-!
# Sign-Reversing Involution and GOOD-Pair Decomposition

This module constructs the combinatorial pair space `WalkLsdPair V r`, partitions it into GOOD
and BAD pairs, defines the sign-reversing involution on BAD pairs, and proves the $r$-to-$1$
GOOD-pair decomposition into linear subdigraphs of length $r$.

## Main declarations

- `WalkLsdPair`, `WalkLsdPair.weight`, `sum_walkLsdPair_weight`: pairs `(c, γ)` of a nonempty
  closed walk and a linear subdigraph of total length `r`, and their signed weight sum.
- `WalkLsdPair.IsGood`, `WalkLsdPair.IsBad`: partition into simple disjoint pairs and bad pairs.
- `badInvolution`, `badInvolution_involutive`, `badInvolution_ne`, `weight_badInvolution`,
  `sum_badPairs_eq_zero`: sign-reversing fixed-point-free involution on BAD pairs.
- `goodPairEquivVertexInLsd`, `sum_goodPairs_eq`, `sum_walkLsdPair_weight_add_mul_lsd`:
  $r$-to-$1$ correspondence for GOOD pairs and the combinatorial recurrence identity.
-/

public section

open scoped Finset
open PaperLib

namespace Papers.arxiv_2511_06689

/-! ### Pair Space `WalkLsdPair` -/

/-- Ordered pairs `(c, γ)` consisting of a closed walk `c` of length `1 ≤ m ≤ r` and a linear
subdigraph `γ` with `m + γ.length = r`. -/
@[expose] def WalkLsdPair (V : Type*) [Fintype V] [DecidableEq V] (r : ℕ) : Type _ :=
  { p : (Σ m : Fin (r + 1), ClosedWalk V m.1) × LinearSubdigraph V //
    1 ≤ p.1.1.1 ∧ p.1.1.1 + p.2.length = r }

/-- Decidable equality on `WalkLsdPair V r`. -/
instance instDecidableEqWalkLsdPair {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ} :
    DecidableEq (WalkLsdPair V r) :=
  inferInstanceAs
    (DecidableEq
      { p : (Σ m : Fin (r + 1), ClosedWalk V m.1) × LinearSubdigraph V //
        1 ≤ p.1.1.1 ∧ p.1.1.1 + p.2.length = r })

/-- Finiteness of `WalkLsdPair V r`. -/
noncomputable instance instFintypeWalkLsdPair {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ} :
    Fintype (WalkLsdPair V r) := by
  classical
  exact inferInstanceAs
    (Fintype
      { p : (Σ m : Fin (r + 1), ClosedWalk V m.1) × LinearSubdigraph V //
        1 ≤ p.1.1.1 ∧ p.1.1.1 + p.2.length = r })

namespace WalkLsdPair

section Basic
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}

/-- The length of the closed walk component of a `WalkLsdPair`. -/
@[expose] def walkLen (p : WalkLsdPair V r) : ℕ :=
  p.1.1.1.1

theorem walkLen_def (p : WalkLsdPair V r) : p.walkLen = p.1.1.1.1 := rfl

/-- The closed walk component of a `WalkLsdPair`. -/
@[expose] def walk (p : WalkLsdPair V r) : ClosedWalk V p.walkLen :=
  p.1.1.2

theorem walk_def (p : WalkLsdPair V r) : p.walk = p.1.1.2 := rfl

/-- The linear subdigraph component of a `WalkLsdPair`. -/
@[expose] def lsd (p : WalkLsdPair V r) : LinearSubdigraph V :=
  p.1.2

theorem lsd_def (p : WalkLsdPair V r) : p.lsd = p.1.2 := rfl

/-- The closed walk of any `WalkLsdPair` has length at least `1`. -/
theorem one_le_walkLen (p : WalkLsdPair V r) : 1 ≤ p.walkLen :=
  p.2.1

/-- The closed walk length of any `WalkLsdPair V r` is at most `r`. -/
theorem walkLen_le (p : WalkLsdPair V r) : p.walkLen ≤ r :=
  Nat.lt_succ_iff.mp p.1.1.1.2

/-- The walk length and linear subdigraph length of `p : WalkLsdPair V r` sum to `r`. -/
theorem length_add (p : WalkLsdPair V r) : p.walkLen + p.lsd.length = r :=
  p.2.2

/-- Smart constructor for `WalkLsdPair V r` from a closed walk `c` of length `1 ≤ m` and a linear
subdigraph `γ` satisfying `m + γ.length = r`. -/
@[expose] def mk' {m : ℕ} (hm1 : 1 ≤ m) (c : ClosedWalk V m) (γ : LinearSubdigraph V)
    (hlen : m + γ.length = r) : WalkLsdPair V r :=
  ⟨⟨⟨⟨m, Nat.lt_succ_of_le (Nat.le.intro hlen)⟩, c⟩, γ⟩, ⟨hm1, hlen⟩⟩

@[simp, grind =]
theorem walkLen_mk' {m : ℕ} (hm1 : 1 ≤ m) (c : ClosedWalk V m) (γ : LinearSubdigraph V)
    (hlen : m + γ.length = r) : (mk' hm1 c γ hlen).walkLen = m := rfl

@[simp, grind =]
theorem walk_mk' {m : ℕ} (hm1 : 1 ≤ m) (c : ClosedWalk V m) (γ : LinearSubdigraph V)
    (hlen : m + γ.length = r) : (mk' hm1 c γ hlen).walk = c := rfl

@[simp, grind =]
theorem lsd_mk' {m : ℕ} (hm1 : 1 ≤ m) (c : ClosedWalk V m) (γ : LinearSubdigraph V)
    (hlen : m + γ.length = r) : (mk' hm1 c γ hlen).lsd = γ := rfl

/-- Extensionality for `WalkLsdPair V r` via walk length, casted walk equality, and linear
subdigraph equality. -/
theorem ext {p₁ p₂ : WalkLsdPair V r} (hlen : p₁.walkLen = p₂.walkLen)
    (hwalk : hlen ▸ p₁.walk = p₂.walk) (hlsd : p₁.lsd = p₂.lsd) : p₁ = p₂ := by
  apply Subtype.ext
  apply Prod.ext
  · rcases p₁ with ⟨⟨⟨⟨m₁, hm₁⟩, c₁⟩, γ₁⟩, _⟩
    rcases p₂ with ⟨⟨⟨⟨m₂, hm₂⟩, c₂⟩, γ₂⟩, _⟩
    change m₁ = m₂ at hlen
    subst hlen
    change c₁ = c₂ at hwalk
    subst hwalk
    rfl
  · exact hlsd

/-- The signed weight `(-1)^c(γ) * w(c) * w(γ)` of a pair `p = (c, γ)`. -/
@[expose] def weight {K : Type*} [CommRing K] (A : Matrix V V K) (p : WalkLsdPair V r) : K :=
  (-1 : K) ^ p.lsd.cycleCount * p.walk.weight A * p.lsd.weight A

theorem weight_def {K : Type*} [CommRing K] (A : Matrix V V K) (p : WalkLsdPair V r) :
    p.weight A = (-1 : K) ^ p.lsd.cycleCount * p.walk.weight A * p.lsd.weight A := rfl

@[simp, grind =]
theorem weight_mk' {K : Type*} [CommRing K] (A : Matrix V V K) {m : ℕ} (hm1 : 1 ≤ m)
    (c : ClosedWalk V m) (γ : LinearSubdigraph V) (hlen : m + γ.length = r) :
    (mk' hm1 c γ hlen).weight A = (-1 : K) ^ γ.cycleCount * c.weight A * γ.weight A := rfl

/-- A pair `(c, γ)` is GOOD if `c` is a simple cycle whose vertex support is disjoint from `γ`. -/
@[expose] def IsGood (p : WalkLsdPair V r) : Prop :=
  ∃ hc : p.walk.IsSimpleCycle, Disjoint (p.walk.toConcreteCycle hc).support p.lsd.vertices

theorem isGood_def (p : WalkLsdPair V r) :
    p.IsGood =
      (∃ hc : p.walk.IsSimpleCycle, Disjoint (p.walk.toConcreteCycle hc).support p.lsd.vertices) :=
  rfl

theorem isGood_iff (p : WalkLsdPair V r) :
    p.IsGood ↔
      ∃ hc : p.walk.IsSimpleCycle, Disjoint (p.walk.toConcreteCycle hc).support p.lsd.vertices :=
  Iff.rfl

/-- A pair `(c, γ)` is BAD if it is not GOOD. -/
@[expose] def IsBad (p : WalkLsdPair V r) : Prop :=
  ¬ p.IsGood

theorem isBad_def (p : WalkLsdPair V r) : p.IsBad = ¬ p.IsGood := rfl

theorem isBad_iff (p : WalkLsdPair V r) : p.IsBad ↔ ¬ p.IsGood := Iff.rfl

end Basic

end WalkLsdPair

/-- Decidability of `WalkLsdPair.IsGood`. -/
instance instDecidablePredIsGood {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ} :
    DecidablePred (fun p : WalkLsdPair V r ↦ p.IsGood) :=
  fun p ↦
    if hc : p.walk.IsSimpleCycle then
      if hd : Disjoint (p.walk.toConcreteCycle hc).support p.lsd.vertices then
        isTrue ⟨hc, hd⟩
      else
        isFalse fun ⟨_, hd'⟩ ↦ hd hd'
    else
      isFalse fun ⟨hc', _⟩ ↦ hc hc'

/-- Decidability of `WalkLsdPair.IsBad`. -/
instance instDecidablePredIsBad {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ} :
    DecidablePred (fun p : WalkLsdPair V r ↦ p.IsBad) :=
  fun p ↦ inferInstanceAs (Decidable (¬ p.IsGood))

private def walkLsdPairEquivSigma (V : Type*) [Fintype V] [DecidableEq V] (r : ℕ) :
    WalkLsdPair V r ≃
      Σ m : Finset.Ico 1 (r + 1),
        ClosedWalk V m.1 × { γ : LinearSubdigraph V // γ ∈ linearSubdigraphsOfLength V (r - m.1) }
    where
  toFun p :=
    ⟨⟨p.walkLen, Finset.mem_Ico.mpr ⟨p.one_le_walkLen, Nat.lt_succ_of_le p.walkLen_le⟩⟩,
      ⟨p.walk, ⟨p.lsd, mem_linearSubdigraphsOfLength_iff.mpr
        (Nat.eq_sub_of_add_eq' p.length_add)⟩⟩⟩
  invFun q :=
    have hm := Finset.mem_Ico.mp q.1.2
    have hlen := mem_linearSubdigraphsOfLength_iff.mp q.2.2.2
    WalkLsdPair.mk' hm.1 q.2.1 q.2.2.1 (by omega)
  left_inv p := by
    refine WalkLsdPair.ext rfl rfl rfl
  right_inv q := by
    rcases q with ⟨⟨m, hm⟩, ⟨c, ⟨γ, hγ⟩⟩⟩
    rfl

/-- The sum of weights over all pairs in `WalkLsdPair V r` decomposes as the convolution sum of
closed-walk weight sums and signed linear-subdigraph weight sums. -/
theorem sum_walkLsdPair_weight {V K : Type*} [Fintype V] [DecidableEq V] [CommRing K]
    (A : Matrix V V K) (r : ℕ) :
    ∑ p : WalkLsdPair V r, p.weight A =
      ∑ m ∈ Finset.Ico 1 (r + 1), closedWalkWeightSum A m * lsdSignedWeightSum A (r - m) := by
  rw [Fintype.sum_equiv (walkLsdPairEquivSigma V r) (fun p ↦ p.weight A) (fun q ↦
    (-1 : K) ^ q.2.2.1.cycleCount * q.2.1.weight A * q.2.2.1.weight A)
    (fun p ↦ WalkLsdPair.weight_def A p)]
  rw [Fintype.sum_sigma]
  rw [← Finset.sum_attach (Finset.Ico 1 (r + 1))]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Fintype.sum_prod_type]
  rw [closedWalkWeightSum_def, lsdSignedWeightSum_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Finset.mul_sum, ← Finset.sum_attach (linearSubdigraphsOfLength V (r - m.1))]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  ring

/-! ### Cycle Lookup and Walk Surgery Helpers -/

private lemma vertices_cast_closedWalk {V : Type*} {m n : ℕ} (h : m = n) (w : ClosedWalk V m)
    (t : ℕ) (ht : t < n + 1) :
    (h ▸ w).vertices ⟨t, ht⟩ = w.vertices ⟨t, h ▸ ht⟩ := by
  subst h
  rfl

private lemma weight_cast_closedWalk {V K : Type*} [CommSemiring K] {m n : ℕ} (h : m = n)
    (A : Matrix V V K) (w : ClosedWalk V m) :
    (h ▸ w).weight A = w.weight A := by
  subst h
  rfl

private lemma cast_closedWalk_ext {V : Type*} {m n : ℕ} (h : m = n) (w : ClosedWalk V m)
    (c : ClosedWalk V n)
    (hvert : ∀ (t : ℕ) (ht : t < n + 1), w.vertices ⟨t, h ▸ ht⟩ = c.vertices ⟨t, ht⟩) :
    h ▸ w = c := by
  subst h
  ext t
  exact hvert t.1 t.2

private noncomputable def cycleAtVertex {V : Type*} [Fintype V] [DecidableEq V]
    (γ : LinearSubdigraph V) (v : V) (hv : v ∈ γ.vertices) : Equiv.Perm.ConcreteCycle V := by
  classical
  exact Classical.choose (Finset.mem_biUnion.mp (by rwa [← LinearSubdigraph.vertices_def]))

private lemma cycleAtVertex_mem {V : Type*} [Fintype V] [DecidableEq V]
    (γ : LinearSubdigraph V) (v : V) (hv : v ∈ γ.vertices) :
    cycleAtVertex γ v hv ∈ γ.cycles := by
  classical
  exact (Classical.choose_spec
    (Finset.mem_biUnion.mp (by rwa [← LinearSubdigraph.vertices_def]))).1

private lemma mem_support_cycleAtVertex {V : Type*} [Fintype V] [DecidableEq V]
    (γ : LinearSubdigraph V) (v : V) (hv : v ∈ γ.vertices) :
    v ∈ (cycleAtVertex γ v hv).support := by
  classical
  exact (Classical.choose_spec
    (Finset.mem_biUnion.mp (by rwa [← LinearSubdigraph.vertices_def]))).2

private lemma eq_cycleAtVertex {V : Type*} [Fintype V] [DecidableEq V]
    (γ : LinearSubdigraph V) (v : V) (hv : v ∈ γ.vertices)
    {b : Equiv.Perm.ConcreteCycle V} (hb : b ∈ γ.cycles) (hvb : v ∈ b.support) :
    b = cycleAtVertex γ v hv := by
  by_contra hne
  exact Finset.disjoint_left.mp
    (γ.pairwiseDisjoint hb (cycleAtVertex_mem γ v hv) hne)
    hvb (mem_support_cycleAtVertex γ v hv)

private def spliceWalk {V : Type*} {m q : ℕ} (c : ClosedWalk V m) (k : ℕ) (hk : k < m)
    (hq : 1 ≤ q) (w : ClosedWalk V q) : ClosedWalk V (m + q) :=
  ⟨Walk.mk fun t ↦
    have ht : t.1 < m + q + 1 := t.2
    if h1 : t.1 ≤ k then
      c.vertices ⟨t.1, by omega⟩
    else if h2 : t.1 ≤ k + q then
      w.vertices ⟨t.1 - k, by omega⟩
    else
      c.vertices ⟨t.1 - q, by omega⟩, by
    simp only [Walk.start_mk, Walk.finish_mk, Fin.val_zero, Fin.val_last]
    have h0 : (0 : ℕ) ≤ k := Nat.zero_le k
    have hnot1 : ¬ m + q ≤ k := by omega
    have hnot2 : ¬ m + q ≤ k + q := by omega
    simp only [h0, ↓reduceDIte, hnot1, hnot2, Nat.add_sub_cancel]
    have hc0 : (⟨0, Nat.succ_pos m⟩ : Fin (m + 1)) = 0 := Fin.ext rfl
    have hcm : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) = Fin.last m := Fin.ext rfl
    rw [hc0, hcm]
    exact c.vertices_zero_eq_last⟩

private lemma spliceWalk_vertices_le {V : Type*} {m q : ℕ} (c : ClosedWalk V m) (k : ℕ)
    (hk : k < m) (hq : 1 ≤ q) (w : ClosedWalk V q)
    {t : ℕ} (ht : t ≤ k) :
    (spliceWalk c k hk hq w).vertices ⟨t, by omega⟩ =
      c.vertices ⟨t, by omega⟩ := by
  rw [spliceWalk, ClosedWalk.vertices_mk, Walk.vertices_mk]
  simp [ht]

private lemma spliceWalk_vertices_mid {V : Type*} {m q : ℕ} (c : ClosedWalk V m) (k : ℕ)
    (hk : k < m) (hq : 1 ≤ q) (w : ClosedWalk V q)
    (hw0 : w.vertices 0 = c.vertices ⟨k, Nat.lt_succ_of_lt hk⟩)
    {t : ℕ} (hkt : k ≤ t) (htq : t ≤ k + q) :
    (spliceWalk c k hk hq w).vertices ⟨t, by omega⟩ =
      w.vertices ⟨t - k, by omega⟩ := by
  rw [spliceWalk, ClosedWalk.vertices_mk, Walk.vertices_mk]
  by_cases htk : t = k
  · subst htk
    simp only [le_refl, ↓reduceDIte, Nat.sub_self]
    have hwz : (⟨0, Nat.succ_pos q⟩ : Fin (q + 1)) = 0 := Fin.ext rfl
    rw [hwz, hw0]
  · have hnot : ¬ t ≤ k := by omega
    simp [hnot, htq]

private lemma spliceWalk_vertices_ge {V : Type*} {m q : ℕ} (c : ClosedWalk V m) (k : ℕ)
    (hk : k < m) (hq : 1 ≤ q) (w : ClosedWalk V q)
    (hw0 : w.vertices 0 = c.vertices ⟨k, Nat.lt_succ_of_lt hk⟩)
    {t : ℕ} (ht : k + q ≤ t) (htm : t < m + q + 1) :
    (spliceWalk c k hk hq w).vertices ⟨t, htm⟩ =
      c.vertices ⟨t - q, by omega⟩ := by
  rw [spliceWalk, ClosedWalk.vertices_mk, Walk.vertices_mk]
  have hnot1 : ¬ t ≤ k := by omega
  by_cases hteq : t = k + q
  · subst hteq
    simp only [hnot1, ↓reduceDIte, le_refl, Nat.add_sub_cancel_left, Nat.add_sub_cancel]
    have hwlast : (⟨q, Nat.lt_succ_self q⟩ : Fin (q + 1)) = Fin.last q := Fin.ext rfl
    rw [hwlast, ← w.vertices_zero_eq_last, hw0]
  · have hnot2 : ¬ t ≤ k + q := by omega
    simp [hnot1, hnot2]

private def spliceEdgeEquiv (m q k : ℕ) (hk : k < m) :
    Fin m ⊕ Fin q ≃ Fin (m + q) where
  toFun
    | Sum.inl i => if i.1 < k then ⟨i.1, by omega⟩ else ⟨i.1 + q, by omega⟩
    | Sum.inr j => ⟨k + j.1, by omega⟩
  invFun t :=
    have ht : t.1 < m + q := t.2
    if h1 : t.1 < k then Sum.inl ⟨t.1, by omega⟩
    else if h2 : t.1 < k + q then Sum.inr ⟨t.1 - k, by omega⟩
    else Sum.inl ⟨t.1 - q, by omega⟩
  left_inv
    | Sum.inl i => by
      by_cases hi : i.1 < k
      · simp [hi]
      · have hnot1 : ¬ i.1 + q < k := by omega
        have hnot2 : ¬ i.1 + q < k + q := by omega
        simp [hi, hnot1, hnot2]
    | Sum.inr j => by
      have hnot : ¬ k + j.1 < k := by omega
      have hlt : k + j.1 < k + q := by omega
      simp [hnot, hlt]
  right_inv t := by
    by_cases ht1 : t.1 < k
    · simp [ht1]
    · by_cases ht2 : t.1 < k + q
      · simp only [ht1, ↓reduceDIte, ht2]
        ext; dsimp; omega
      · have hnot : ¬ t.1 - q < k := by omega
        simp only [ht1, ↓reduceDIte, ht2, hnot]
        ext; dsimp; omega

private lemma spliceWalk_weight {V K : Type*} [CommSemiring K] (A : Matrix V V K)
    {m q : ℕ} (c : ClosedWalk V m) (k : ℕ) (hk : k < m) (hq : 1 ≤ q)
    (w : ClosedWalk V q) (hw0 : w.vertices 0 = c.vertices ⟨k, Nat.lt_succ_of_lt hk⟩) :
    (spliceWalk c k hk hq w).weight A = c.weight A * w.weight A := by
  let s := spliceWalk c k hk hq w
  change s.weight A = c.weight A * w.weight A
  rw [ClosedWalk.weight_def, Walk.weight_def, ClosedWalk.weight_def, Walk.weight_def,
    ClosedWalk.weight_def, Walk.weight_def]
  simp_rw [← ClosedWalk.vertices_def]
  rw [← Fintype.prod_equiv (spliceEdgeEquiv m q k hk)
    (fun e : Fin m ⊕ Fin q ↦ match e with
      | Sum.inl i => A (c.vertices i.castSucc) (c.vertices i.succ)
      | Sum.inr j => A (w.vertices j.castSucc) (w.vertices j.succ))
    (fun t : Fin (m + q) ↦ A (s.vertices t.castSucc) (s.vertices t.succ))]
  · rw [Fintype.prod_sum_type]
  · intro e
    rcases e with i | j
    · dsimp [spliceEdgeEquiv]
      by_cases hi : i.1 < k
      · simp only [hi, ↓reduceIte]
        have h1 := spliceWalk_vertices_le c k hk hq w (t := i.1) (by omega)
        have h2 := spliceWalk_vertices_le c k hk hq w (t := i.1 + 1) (by omega)
        change A (c.vertices ⟨i.1, _⟩) (c.vertices ⟨i.1 + 1, _⟩) =
          A (s.vertices ⟨i.1, _⟩) (s.vertices ⟨i.1 + 1, _⟩)
        rw [h1, h2]
      · simp only [hi, ↓reduceIte]
        have h1 := spliceWalk_vertices_ge c k hk hq w hw0 (t := i.1 + q) (by omega) (by omega)
        have h2 := spliceWalk_vertices_ge c k hk hq w hw0 (t := i.1 + q + 1) (by omega) (by omega)
        change A (c.vertices ⟨i.1, _⟩) (c.vertices ⟨i.1 + 1, _⟩) =
          A (s.vertices ⟨i.1 + q, _⟩) (s.vertices ⟨i.1 + q + 1, _⟩)
        rw [h1, h2]
        simp only [Nat.add_sub_cancel]
        have heq : (i.1 + q + 1) - q = i.1 + 1 := by omega
        simp_rw [heq]
    · dsimp [spliceEdgeEquiv]
      have h1 := spliceWalk_vertices_mid c k hk hq w hw0 (t := k + j.1) (by omega) (by omega)
      have h2 := spliceWalk_vertices_mid c k hk hq w hw0 (t := k + j.1 + 1) (by omega) (by omega)
      change A (w.vertices ⟨j.1, _⟩) (w.vertices ⟨j.1 + 1, _⟩) =
        A (s.vertices ⟨k + j.1, _⟩) (s.vertices ⟨k + j.1 + 1, _⟩)
      rw [h1, h2]
      simp only [Nat.add_sub_cancel_left]
      have heq : (k + j.1 + 1) - k = j.1 + 1 := by omega
      simp_rw [heq]

private def subWalkCycle {V : Type*} {m : ℕ} (c : ClosedWalk V m) {j k : ℕ}
    (hjk : j < k) (hkm : k < m)
    (hjk_eq : c.vertices ⟨j, Nat.lt_succ_of_lt (hjk.trans hkm)⟩ =
      c.vertices ⟨k, Nat.lt_succ_of_lt hkm⟩) : ClosedWalk V (k - j) :=
  ⟨Walk.mk fun t ↦ c.vertices ⟨j + t.1, by omega⟩, by
    simp only [Walk.start_mk, Walk.finish_mk, Fin.val_zero, Fin.val_last, Nat.add_zero]
    have hadd : j + (k - j) = k := Nat.add_sub_of_le (le_of_lt hjk)
    simp_rw [hadd]
    exact hjk_eq⟩

private lemma subWalkCycle_vertices {V : Type*} {m : ℕ} (c : ClosedWalk V m) {j k : ℕ}
    (hjk : j < k) (hkm : k < m)
    (hjk_eq : c.vertices ⟨j, Nat.lt_succ_of_lt (hjk.trans hkm)⟩ =
      c.vertices ⟨k, Nat.lt_succ_of_lt hkm⟩)
    (t : Fin (k - j + 1)) :
    (subWalkCycle c hjk hkm hjk_eq).vertices t = c.vertices ⟨j + t.1, by omega⟩ := rfl

private def exciseWalk {V : Type*} {m : ℕ} (c : ClosedWalk V m) {j k : ℕ}
    (hjk : j < k) (hkm : k < m)
    (_hjk_eq : c.vertices ⟨j, Nat.lt_succ_of_lt (hjk.trans hkm)⟩ =
      c.vertices ⟨k, Nat.lt_succ_of_lt hkm⟩) : ClosedWalk V (m - (k - j)) :=
  ⟨Walk.mk fun t ↦
    have ht : t.1 < m - (k - j) + 1 := t.2
    if t.1 ≤ j then
      c.vertices ⟨t.1, by omega⟩
    else
      c.vertices ⟨t.1 + (k - j), by omega⟩, by
    simp only [Walk.start_mk, Walk.finish_mk, Fin.val_zero, Fin.val_last]
    have h0 : (0 : ℕ) ≤ j := Nat.zero_le j
    have hnot : ¬ m - (k - j) ≤ j := by omega
    have hadd : m - (k - j) + (k - j) = m := Nat.sub_add_cancel (by omega)
    simp only [h0, ↓reduceIte, hnot]
    simp_rw [hadd]
    have hc0 : (⟨0, Nat.succ_pos m⟩ : Fin (m + 1)) = 0 := Fin.ext rfl
    have hcm : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) = Fin.last m := Fin.ext rfl
    rw [hc0, hcm]
    exact c.vertices_zero_eq_last⟩

private lemma exciseWalk_vertices_le {V : Type*} {m : ℕ} (c : ClosedWalk V m) {j k : ℕ}
    (hjk : j < k) (hkm : k < m)
    (hjk_eq : c.vertices ⟨j, Nat.lt_succ_of_lt (hjk.trans hkm)⟩ =
      c.vertices ⟨k, Nat.lt_succ_of_lt hkm⟩)
    {t : ℕ} (ht : t ≤ j) :
    (exciseWalk c hjk hkm hjk_eq).vertices ⟨t, by omega⟩ = c.vertices ⟨t, by omega⟩ := by
  rw [exciseWalk, ClosedWalk.vertices_mk, Walk.vertices_mk]
  simp [ht]

private lemma exciseWalk_vertices_ge {V : Type*} {m : ℕ} (c : ClosedWalk V m) {j k : ℕ}
    (hjk : j < k) (hkm : k < m)
    (hjk_eq : c.vertices ⟨j, Nat.lt_succ_of_lt (hjk.trans hkm)⟩ =
      c.vertices ⟨k, Nat.lt_succ_of_lt hkm⟩)
    {t : ℕ} (hjt : j ≤ t) (htm : t < m - (k - j) + 1) :
    (exciseWalk c hjk hkm hjk_eq).vertices ⟨t, htm⟩ =
      c.vertices ⟨t + (k - j), by omega⟩ := by
  rw [exciseWalk, ClosedWalk.vertices_mk, Walk.vertices_mk]
  by_cases htj : t = j
  · subst htj
    simp only [le_refl, ↓reduceIte]
    have hadd : t + (k - t) = k := Nat.add_sub_of_le (le_of_lt hjk)
    simp_rw [hadd]
    exact hjk_eq
  · have hnot : ¬ t ≤ j := by omega
    simp [hnot]

private lemma spliceWalk_exciseWalk_subWalkCycle {V : Type*} {m : ℕ} (c : ClosedWalk V m)
    {j k : ℕ} (hjk : j < k) (hkm : k < m)
    (hjk_eq : c.vertices ⟨j, Nat.lt_succ_of_lt (hjk.trans hkm)⟩ =
      c.vertices ⟨k, Nat.lt_succ_of_lt hkm⟩) :
    (Nat.sub_add_cancel (by omega : k - j ≤ m)) ▸
      spliceWalk (exciseWalk c hjk hkm hjk_eq) j (by omega) (by omega)
        (subWalkCycle c hjk hkm hjk_eq) = c := by
  have hw0 : (subWalkCycle c hjk hkm hjk_eq).vertices 0 =
      (exciseWalk c hjk hkm hjk_eq).vertices ⟨j, by omega⟩ := by
    simp only [subWalkCycle_vertices, Fin.val_zero, Nat.add_zero,
      exciseWalk_vertices_le c hjk hkm hjk_eq le_rfl]
  refine cast_closedWalk_ext (Nat.sub_add_cancel (by omega : k - j ≤ m)) _ c fun t ht ↦ ?_
  by_cases htj : t ≤ j
  · rw [spliceWalk_vertices_le _ _ _ _ _ htj, exciseWalk_vertices_le _ _ _ _ htj]
  · by_cases htk : t ≤ j + (k - j)
    · rw [spliceWalk_vertices_mid _ _ _ _ _ hw0 (by omega) htk, subWalkCycle_vertices]
      have hadd : j + (t - j) = t := by omega
      simp_rw [hadd]
    · have ht' : t < m - (k - j) + (k - j) + 1 :=
        (Nat.sub_add_cancel (by omega : k - j ≤ m)).symm ▸ ht
      rw [spliceWalk_vertices_ge _ _ _ _ _ hw0 (by omega) ht',
        exciseWalk_vertices_ge _ _ _ _ (by omega) (by omega)]
      have hadd : t - (k - j) + (k - j) = t := by omega
      simp_rw [hadd]

private lemma exciseWalk_weight {V K : Type*} [CommSemiring K] (A : Matrix V V K)
    {m : ℕ} (c : ClosedWalk V m) {j k : ℕ} (hjk : j < k) (hkm : k < m)
    (hjk_eq : c.vertices ⟨j, Nat.lt_succ_of_lt (hjk.trans hkm)⟩ =
      c.vertices ⟨k, Nat.lt_succ_of_lt hkm⟩) :
    (exciseWalk c hjk hkm hjk_eq).weight A * (subWalkCycle c hjk hkm hjk_eq).weight A =
      c.weight A := by
  have hw0 : (subWalkCycle c hjk hkm hjk_eq).vertices 0 =
      (exciseWalk c hjk hkm hjk_eq).vertices ⟨j, by omega⟩ := by
    simp only [subWalkCycle_vertices, Fin.val_zero, Nat.add_zero,
      exciseWalk_vertices_le c hjk hkm hjk_eq le_rfl]
  rw [← spliceWalk_weight A (exciseWalk c hjk hkm hjk_eq) j (by omega) (by omega)
    (subWalkCycle c hjk hkm hjk_eq) hw0,
    ← weight_cast_closedWalk (Nat.sub_add_cancel (by omega : k - j ≤ m)) A,
    spliceWalk_exciseWalk_subWalkCycle]

/-! ### Characterization of BAD Pairs -/

private def badEventAt {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
    (p : WalkLsdPair V r) (k : ℕ) : Prop :=
  ∃ hk : k < p.walkLen,
    p.walk.vertices ⟨k, Nat.lt_succ_of_lt hk⟩ ∈ p.lsd.vertices ∨
      ∃ j : Fin k, p.walk.vertices ⟨j.1, Nat.lt_succ_of_lt (j.2.trans hk)⟩ =
        p.walk.vertices ⟨k, Nat.lt_succ_of_lt hk⟩

private instance instDecidablePredBadEventAt {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
    (p : WalkLsdPair V r) : DecidablePred (badEventAt p) :=
  fun k ↦
    if hk : k < p.walkLen then
      decidable_of_iff
        (p.walk.vertices ⟨k, Nat.lt_succ_of_lt hk⟩ ∈ p.lsd.vertices ∨
          ∃ j : Fin k, p.walk.vertices ⟨j.1, Nat.lt_succ_of_lt (j.2.trans hk)⟩ =
            p.walk.vertices ⟨k, Nat.lt_succ_of_lt hk⟩)
        ⟨fun h ↦ ⟨hk, h⟩, fun ⟨_, h⟩ ↦ h⟩
    else
      isFalse fun ⟨hk', _⟩ ↦ hk hk'

/-- A pair `p = (c, γ)` is BAD if and only if at some step `k < p.walkLen`, either the walk visits
a vertex of `γ` or repeats an earlier vertex at step `j < k`. -/
theorem isBad_iff_exists {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
    (p : WalkLsdPair V r) :
    p.IsBad ↔
      ∃ (k : ℕ) (hk : k < p.walkLen),
        p.walk.vertices ⟨k, Nat.lt_succ_of_lt hk⟩ ∈ p.lsd.vertices ∨
          ∃ (j : ℕ) (hj : j < k),
            p.walk.vertices ⟨j, Nat.lt_succ_of_lt (hj.trans hk)⟩ =
              p.walk.vertices ⟨k, Nat.lt_succ_of_lt hk⟩ := by
  rw [WalkLsdPair.isBad_iff, WalkLsdPair.isGood_iff]
  constructor
  · intro hbad
    by_cases hsimple : p.walk.IsSimpleCycle
    · have hndisj : ¬ Disjoint (p.walk.toConcreteCycle hsimple).support p.lsd.vertices :=
        fun hd ↦ hbad ⟨hsimple, hd⟩
      rw [Finset.not_disjoint_iff] at hndisj
      obtain ⟨v, hv1, hv2⟩ := hndisj
      rw [support_toConcreteCycle, Finset.mem_image] at hv1
      obtain ⟨t, _, rfl⟩ := hv1
      refine ⟨t.1, t.2, Or.inl ?_⟩
      exact hv2
    · rw [ClosedWalk.isSimpleCycle_iff] at hsimple
      push Not at hsimple
      have hinj := hsimple p.one_le_walkLen
      rw [Function.Injective] at hinj
      push Not at hinj
      obtain ⟨t₁, t₂, heq, hne⟩ := hinj
      rcases lt_trichotomy t₁.1 t₂.1 with hlt | heq' | hgt
      · refine ⟨t₂.1, t₂.2, Or.inr ⟨t₁.1, hlt, ?_⟩⟩
        exact heq
      · exact (hne (Fin.ext heq')).elim
      · refine ⟨t₁.1, t₁.2, Or.inr ⟨t₂.1, hgt, ?_⟩⟩
        exact heq.symm
  · rintro ⟨k, hk, hmem | ⟨j, hj, heq⟩⟩ ⟨hsimple, hdisj⟩
    · have hsupp : p.walk.vertices ⟨k, Nat.lt_succ_of_lt hk⟩ ∈
          (p.walk.toConcreteCycle hsimple).support := by
        rw [support_toConcreteCycle, Finset.mem_image]
        exact ⟨⟨k, hk⟩, Finset.mem_univ _, rfl⟩
      exact Finset.disjoint_left.mp hdisj hsupp hmem
    · have hinj := @hsimple.2 ⟨j, hj.trans hk⟩ ⟨k, hk⟩ heq
      have hval := congrArg Fin.val hinj
      dsimp at hval
      omega

/-! ### Sign-Reversing Involution on BAD Pairs -/

private lemma badEventAt_exists_of_isBad {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
    {p : WalkLsdPair V r} (hp : p.IsBad) : ∃ k, badEventAt p k := by
  obtain ⟨k, hk, h⟩ := (isBad_iff_exists p).mp hp
  rcases h with hmem | ⟨j, hj, heq⟩
  · exact ⟨k, hk, Or.inl hmem⟩
  · exact ⟨k, hk, Or.inr ⟨⟨j, hj⟩, heq⟩⟩

private lemma isBad_of_badEventAt {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
    {p : WalkLsdPair V r} {k : ℕ} (hk : badEventAt p k) : p.IsBad := by
  rw [isBad_iff_exists]
  rcases hk with ⟨hk, hmem | ⟨j, heq⟩⟩
  · exact ⟨k, hk, Or.inl hmem⟩
  · exact ⟨k, hk, Or.inr ⟨j.1, j.2, heq⟩⟩

private lemma badEventAt_min_notMem {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
    {p : WalkLsdPair V r} {k : ℕ} (hk : k < p.walkLen)
    (hno : ∀ i < k, ¬ badEventAt p i) {i : ℕ} (hik : i < k) :
    p.walk.vertices ⟨i, Nat.lt_succ_of_lt (hik.trans hk)⟩ ∉ p.lsd.vertices :=
  fun hmem ↦ hno i hik ⟨hik.trans hk, Or.inl hmem⟩

private lemma badEventAt_min_inj {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
    {p : WalkLsdPair V r} {k : ℕ} (hk : k < p.walkLen)
    (hno : ∀ i < k, ¬ badEventAt p i) {i₁ i₂ : ℕ} (h1 : i₁ < k) (h2 : i₂ < k)
    (heq : p.walk.vertices ⟨i₁, Nat.lt_succ_of_lt (h1.trans hk)⟩ =
      p.walk.vertices ⟨i₂, Nat.lt_succ_of_lt (h2.trans hk)⟩) : i₁ = i₂ := by
  rcases lt_trichotomy i₁ i₂ with hlt | heqi | hgt
  · exact False.elim (hno i₂ h2 ⟨h2.trans hk, Or.inr ⟨⟨i₁, hlt⟩, heq⟩⟩)
  · exact heqi
  · exact False.elim (hno i₁ h1 ⟨h1.trans hk, Or.inr ⟨⟨i₂, hgt⟩, heq.symm⟩⟩)

private lemma concreteCycleToClosedWalk_vertices_zero {V : Type*} [Fintype V] [DecidableEq V]
    (b : Equiv.Perm.ConcreteCycle V) (x : V) (hx : x ∈ b.support) :
    (concreteCycleToClosedWalk b x hx).vertices 0 = x := by
  rw [concreteCycleToClosedWalk_vertices, Fin.val_zero, pow_zero, Equiv.Perm.one_apply]

private lemma concreteCycle_toPerm_mem_support {V : Type*} [Fintype V] [DecidableEq V]
    (b : Equiv.Perm.ConcreteCycle V) {x : V} (hx : x ∈ b.support) : b.toPerm x ∈ b.support := by
  cases b with
  | singleton y =>
    rw [Equiv.Perm.ConcreteCycle.support_def] at hx ⊢
    rw [Equiv.Perm.ConcreteCycle.toPerm_def, Equiv.Perm.one_apply]
    exact hx
  | ofIsCycle c hc =>
    rw [Equiv.Perm.ConcreteCycle.support_def] at hx ⊢
    rw [Equiv.Perm.ConcreteCycle.toPerm_def]
    exact Equiv.Perm.apply_mem_support.mpr hx

private lemma concreteCycleToClosedWalk_vertices_mem_support {V : Type*} [Fintype V]
    [DecidableEq V] (b : Equiv.Perm.ConcreteCycle V) (x : V) (hx : x ∈ b.support)
    (t : Fin (cycleLength b + 1)) :
    (concreteCycleToClosedWalk b x hx).vertices t ∈ b.support := by
  rw [concreteCycleToClosedWalk_vertices]
  induction t.1 with
  | zero => simpa using hx
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact concreteCycle_toPerm_mem_support b ih

private lemma subWalkCycle_isSimpleCycle {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
    {p : WalkLsdPair V r} {k j : ℕ} (hk : k < p.walkLen) (hjk : j < k)
    (hjk_eq : p.walk.vertices ⟨j, Nat.lt_succ_of_lt (hjk.trans hk)⟩ =
      p.walk.vertices ⟨k, Nat.lt_succ_of_lt hk⟩)
    (hno : ∀ i < k, ¬ badEventAt p i) :
    (subWalkCycle p.walk hjk hk hjk_eq).IsSimpleCycle := by
  rw [ClosedWalk.isSimpleCycle_iff]
  refine ⟨by omega, fun t₁ t₂ ht ↦ ?_⟩
  simp only [subWalkCycle_vertices, Fin.val_castSucc] at ht
  have hi1 : j + t₁.1 < k := by omega
  have hi2 : j + t₂.1 < k := by omega
  have heq := badEventAt_min_inj hk hno hi1 hi2 ht
  exact Fin.ext (by omega)

private lemma disjoint_support_subWalkCycle {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
    {p : WalkLsdPair V r} {k j : ℕ} (hk : k < p.walkLen) (hjk : j < k)
    (hjk_eq : p.walk.vertices ⟨j, Nat.lt_succ_of_lt (hjk.trans hk)⟩ =
      p.walk.vertices ⟨k, Nat.lt_succ_of_lt hk⟩)
    (hno : ∀ i < k, ¬ badEventAt p i)
    (hsimple : (subWalkCycle p.walk hjk hk hjk_eq).IsSimpleCycle) :
    Disjoint ((subWalkCycle p.walk hjk hk hjk_eq).toConcreteCycle hsimple).support
      p.lsd.vertices := by
  rw [support_toConcreteCycle, Finset.disjoint_left]
  intro v hv
  rw [Finset.mem_image] at hv
  obtain ⟨t, _, rfl⟩ := hv
  have ht : t.1 < k - j := t.2
  rw [subWalkCycle_vertices]
  simpa only [Fin.val_castSucc] using badEventAt_min_notMem hk hno (by omega)

private noncomputable def badScenario1 {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
    (p : WalkLsdPair V r) (k : ℕ) (hk : k < p.walkLen)
    (hy : p.walk.vertices ⟨k, Nat.lt_succ_of_lt hk⟩ ∈ p.lsd.vertices) : WalkLsdPair V r :=
  let y := p.walk.vertices ⟨k, Nat.lt_succ_of_lt hk⟩
  let b := cycleAtVertex p.lsd y hy
  let q := cycleLength b
  let w := concreteCycleToClosedWalk b y (mem_support_cycleAtVertex p.lsd y hy)
  let c' := spliceWalk p.walk k hk (one_le_cycleLength b) w
  let γ' := p.lsd.erase b
  have hmem : b ∈ p.lsd.cycles := cycleAtVertex_mem p.lsd y hy
  have hsub : b.support ⊆ p.lsd.vertices :=
    Finset.subset_biUnion_of_mem Equiv.Perm.ConcreteCycle.support hmem
  have hqle : q ≤ p.lsd.length := by
    change #b.support ≤ #p.lsd.vertices
    exact Finset.card_le_card hsub
  have hlen' : p.walkLen + q + γ'.length = r := by
    rw [LinearSubdigraph.length_erase hmem]
    have hadd := p.length_add
    omega
  WalkLsdPair.mk' (by have h1 := p.one_le_walkLen; omega) c' γ' hlen'

private lemma badScenario1_walkLen {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
    (p : WalkLsdPair V r) (k : ℕ) (hk : k < p.walkLen)
    (hy : p.walk.vertices ⟨k, Nat.lt_succ_of_lt hk⟩ ∈ p.lsd.vertices) :
    (badScenario1 p k hk hy).walkLen =
      p.walkLen + cycleLength (cycleAtVertex p.lsd _ hy) := rfl

private lemma badScenario1_lsd {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
    (p : WalkLsdPair V r) (k : ℕ) (hk : k < p.walkLen)
    (hy : p.walk.vertices ⟨k, Nat.lt_succ_of_lt hk⟩ ∈ p.lsd.vertices) :
    (badScenario1 p k hk hy).lsd = p.lsd.erase (cycleAtVertex p.lsd _ hy) := rfl

private lemma badScenario1_weight {V K : Type*} [Fintype V] [DecidableEq V] [CommRing K]
    (A : Matrix V V K) {r : ℕ} (p : WalkLsdPair V r) (k : ℕ) (hk : k < p.walkLen)
    (hy : p.walk.vertices ⟨k, Nat.lt_succ_of_lt hk⟩ ∈ p.lsd.vertices) :
    (badScenario1 p k hk hy).weight A = - p.weight A := by
  let y := p.walk.vertices ⟨k, Nat.lt_succ_of_lt hk⟩
  let b := cycleAtVertex p.lsd y hy
  let w := concreteCycleToClosedWalk b y (mem_support_cycleAtVertex p.lsd y hy)
  have hmem : b ∈ p.lsd.cycles := cycleAtVertex_mem p.lsd y hy
  have hpos : 1 ≤ p.lsd.cycleCount := by
    rw [LinearSubdigraph.cycleCount_def]
    exact Finset.card_pos.mpr ⟨b, hmem⟩
  have hw0 : w.vertices 0 = y := concreteCycleToClosedWalk_vertices_zero b y _
  have hsgn : (-1 : K) ^ (p.lsd.cycleCount - 1) = - (-1 : K) ^ p.lsd.cycleCount := by
    obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le' hpos
    rw [hc, Nat.add_sub_cancel, pow_succ]
    ring
  rw [badScenario1, WalkLsdPair.weight_mk', LinearSubdigraph.cycleCount_erase hmem, hsgn,
    spliceWalk_weight A p.walk k hk (one_le_cycleLength b) w hw0,
    concreteCycleToClosedWalk_weight, WalkLsdPair.weight_def]
  calc
    -(-1 : K) ^ p.lsd.cycleCount * (p.walk.weight A * cycleWeight A b) * (p.lsd.erase b).weight A
      = -((-1 : K) ^ p.lsd.cycleCount * p.walk.weight A *
          (cycleWeight A b * (p.lsd.erase b).weight A)) := by ring
    _ = -((-1 : K) ^ p.lsd.cycleCount * p.walk.weight A * p.lsd.weight A) := by
          rw [LinearSubdigraph.weight_erase A hmem]

private lemma badScenario1_minBad {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
    (p : WalkLsdPair V r) (k : ℕ) (hk : k < p.walkLen)
    (hy : p.walk.vertices ⟨k, Nat.lt_succ_of_lt hk⟩ ∈ p.lsd.vertices)
    (hno : ∀ i < k, ¬ badEventAt p i) :
    let q := cycleLength (cycleAtVertex p.lsd _ hy)
    let p' := badScenario1 p k hk hy
    (∀ i < k + q, ¬ badEventAt p' i) ∧
      badEventAt p' (k + q) ∧
      p'.walk.vertices ⟨k + q, by rw [badScenario1_walkLen]; omega⟩ ∉ p'.lsd.vertices ∧
      p'.walk.vertices ⟨k, by rw [badScenario1_walkLen]; omega⟩ =
        p'.walk.vertices ⟨k + q, by rw [badScenario1_walkLen]; omega⟩ := by
  dsimp only
  let y := p.walk.vertices ⟨k, Nat.lt_succ_of_lt hk⟩
  let b := cycleAtVertex p.lsd y hy
  let q := cycleLength b
  let w := concreteCycleToClosedWalk b y (mem_support_cycleAtVertex p.lsd y hy)
  let p' := badScenario1 p k hk hy
  have hp'len : p'.walkLen = p.walkLen + q := rfl
  have hqpos : 1 ≤ q := one_le_cycleLength b
  have hw0 : w.vertices 0 = y := concreteCycleToClosedWalk_vertices_zero b y _
  have hmem : b ∈ p.lsd.cycles := cycleAtVertex_mem p.lsd y hy
  have hdisj : Disjoint b.support p'.lsd.vertices := by
    rw [badScenario1_lsd]
    exact LinearSubdigraph.disjoint_support_vertices_erase hmem
  have hp'walk : ∀ {t : ℕ} (ht1 : t < p'.walkLen + 1) (ht2 : t < p.walkLen + q + 1),
      p'.walk.vertices ⟨t, ht1⟩ = (spliceWalk p.walk k hk (one_le_cycleLength b) w).vertices
        ⟨t, ht2⟩ := fun _ _ ↦ rfl
  have hno' : ∀ i < k + q, ¬ badEventAt p' i := by
    intro i hi hbad
    rcases hbad with ⟨hi', hmem' | ⟨⟨l, hl⟩, heq⟩⟩
    · have hi'' : i < p.walkLen + q := hp'len ▸ hi'
      by_cases hik : i < k
      · have hiv : p'.walk.vertices ⟨i, Nat.lt_succ_of_lt hi'⟩ =
            p.walk.vertices ⟨i, Nat.lt_succ_of_lt (hik.trans hk)⟩ := by
          rw [hp'walk _ (by omega), spliceWalk_vertices_le _ _ _ _ _ (le_of_lt hik)]
        rw [hiv] at hmem'
        have hsub : p'.lsd.vertices ⊆ p.lsd.vertices := by
          rw [badScenario1_lsd, LinearSubdigraph.vertices_erase hmem]
          exact Finset.sdiff_subset
        exact badEventAt_min_notMem hk hno hik (hsub hmem')
      · have hiv : p'.walk.vertices ⟨i, Nat.lt_succ_of_lt hi'⟩ =
            w.vertices ⟨i - k, by omega⟩ := by
          rw [hp'walk _ (by omega), spliceWalk_vertices_mid _ _ _ _ _ hw0 (by omega) (by omega)]
        have hsupp : w.vertices ⟨i - k, by omega⟩ ∈ b.support :=
          concreteCycleToClosedWalk_vertices_mem_support b y _ _
        rw [hiv] at hmem'
        exact Finset.disjoint_left.mp hdisj hsupp hmem'
    · have hi'' : i < p.walkLen + q := hp'len ▸ hi'
      by_cases hik : i < k
      · have hli : l < k := hl.trans hik
        have hlv : p'.walk.vertices ⟨l, Nat.lt_succ_of_lt (hl.trans hi')⟩ =
            p.walk.vertices ⟨l, Nat.lt_succ_of_lt (hli.trans hk)⟩ := by
          rw [hp'walk _ (by omega), spliceWalk_vertices_le _ _ _ _ _ (le_of_lt hli)]
        have hiv : p'.walk.vertices ⟨i, Nat.lt_succ_of_lt hi'⟩ =
            p.walk.vertices ⟨i, Nat.lt_succ_of_lt (hik.trans hk)⟩ := by
          rw [hp'walk _ (by omega), spliceWalk_vertices_le _ _ _ _ _ (le_of_lt hik)]
        rw [hlv, hiv] at heq
        have hle := badEventAt_min_inj hk hno hli hik heq
        omega
      · have hiv : p'.walk.vertices ⟨i, Nat.lt_succ_of_lt hi'⟩ =
            w.vertices ⟨i - k, by omega⟩ := by
          rw [hp'walk _ (by omega), spliceWalk_vertices_mid _ _ _ _ _ hw0 (by omega) (by omega)]
        have hisupp : w.vertices ⟨i - k, by omega⟩ ∈ b.support :=
          concreteCycleToClosedWalk_vertices_mem_support b y _ _
        by_cases hlk : l < k
        · have hlv : p'.walk.vertices ⟨l, Nat.lt_succ_of_lt (hl.trans hi')⟩ =
              p.walk.vertices ⟨l, Nat.lt_succ_of_lt (hlk.trans hk)⟩ := by
            rw [hp'walk _ (by omega), spliceWalk_vertices_le _ _ _ _ _ (le_of_lt hlk)]
          rw [hlv, hiv] at heq
          have hbsub : b.support ⊆ p.lsd.vertices :=
            Finset.subset_biUnion_of_mem Equiv.Perm.ConcreteCycle.support hmem
          exact badEventAt_min_notMem hk hno hlk (hbsub (heq ▸ hisupp))
        · have hlv : p'.walk.vertices ⟨l, Nat.lt_succ_of_lt (hl.trans hi')⟩ =
              w.vertices ⟨l - k, by omega⟩ := by
            rw [hp'walk _ (by omega), spliceWalk_vertices_mid _ _ _ _ _ hw0 (by omega) (by omega)]
          rw [hlv, hiv] at heq
          have hsimple := concreteCycleToClosedWalk_isSimpleCycle b y
            (mem_support_cycleAtVertex p.lsd y hy)
          have hinj := @hsimple.2 ⟨l - k, by omega⟩ ⟨i - k, by omega⟩ heq
          have hval := congrArg Fin.val hinj
          dsimp at hval
          omega
  have hkq_len : k + q < p'.walkLen := by
    rw [hp'len]
    omega
  have hkq_eq : p'.walk.vertices ⟨k, by rw [hp'len]; omega⟩ =
      p'.walk.vertices ⟨k + q, by rw [hp'len]; omega⟩ := by
    rw [hp'walk _ (by omega), spliceWalk_vertices_le _ _ _ _ _ le_rfl,
      hp'walk _ (by omega), spliceWalk_vertices_mid _ _ _ _ _ hw0 (by omega) le_rfl]
    simp only [Nat.add_sub_cancel_left]
    have hwlast : (⟨q, Nat.lt_succ_self q⟩ : Fin (q + 1)) = Fin.last q := Fin.ext rfl
    rw [hwlast, ← w.vertices_zero_eq_last, hw0]
  have hkq_not : p'.walk.vertices ⟨k + q, by rw [hp'len]; omega⟩ ∉ p'.lsd.vertices := by
    rw [← hkq_eq, hp'walk _ (by omega), spliceWalk_vertices_le _ _ _ _ _ le_rfl]
    exact Finset.disjoint_left.mp hdisj (mem_support_cycleAtVertex p.lsd y hy)
  have hqpos' : 1 ≤ cycleLength (cycleAtVertex p.lsd _ hy) := one_le_cycleLength _
  refine ⟨hno', ⟨hkq_len, Or.inr ⟨⟨k, by omega⟩, hkq_eq⟩⟩, hkq_not, hkq_eq⟩

private noncomputable def badScenario2 {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
    (p : WalkLsdPair V r) (k : ℕ) (hk : k < p.walkLen) (j : ℕ) (hjk : j < k)
    (hjk_eq : p.walk.vertices ⟨j, Nat.lt_succ_of_lt (hjk.trans hk)⟩ =
      p.walk.vertices ⟨k, Nat.lt_succ_of_lt hk⟩)
    (hno : ∀ i < k, ¬ badEventAt p i) : WalkLsdPair V r :=
  let q := k - j
  let acute_c := subWalkCycle p.walk hjk hk hjk_eq
  let hsimple := subWalkCycle_isSimpleCycle hk hjk hjk_eq hno
  let b := acute_c.toConcreteCycle hsimple
  let hdisj := disjoint_support_subWalkCycle hk hjk hjk_eq hno hsimple
  let c' := exciseWalk p.walk hjk hk hjk_eq
  let γ' := p.lsd.insert b hdisj
  have hlen' : p.walkLen - q + γ'.length = r := by
    rw [LinearSubdigraph.length_insert hdisj, cycleLength_toConcreteCycle acute_c hsimple]
    have hadd := p.length_add
    omega
  WalkLsdPair.mk' (by omega) c' γ' hlen'

private lemma badScenario2_walkLen {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
    (p : WalkLsdPair V r) (k : ℕ) (hk : k < p.walkLen) (j : ℕ) (hjk : j < k)
    (hjk_eq : p.walk.vertices ⟨j, Nat.lt_succ_of_lt (hjk.trans hk)⟩ =
      p.walk.vertices ⟨k, Nat.lt_succ_of_lt hk⟩)
    (hno : ∀ i < k, ¬ badEventAt p i) :
    (badScenario2 p k hk j hjk hjk_eq hno).walkLen = p.walkLen - (k - j) := rfl

private lemma badScenario2_lsd {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
    (p : WalkLsdPair V r) (k : ℕ) (hk : k < p.walkLen) (j : ℕ) (hjk : j < k)
    (hjk_eq : p.walk.vertices ⟨j, Nat.lt_succ_of_lt (hjk.trans hk)⟩ =
      p.walk.vertices ⟨k, Nat.lt_succ_of_lt hk⟩)
    (hno : ∀ i < k, ¬ badEventAt p i) :
    (badScenario2 p k hk j hjk hjk_eq hno).lsd =
      p.lsd.insert ((subWalkCycle p.walk hjk hk hjk_eq).toConcreteCycle
        (subWalkCycle_isSimpleCycle hk hjk hjk_eq hno))
        (disjoint_support_subWalkCycle hk hjk hjk_eq hno
          (subWalkCycle_isSimpleCycle hk hjk hjk_eq hno)) := rfl

private lemma badScenario2_weight {V K : Type*} [Fintype V] [DecidableEq V] [CommRing K]
    (A : Matrix V V K) {r : ℕ} (p : WalkLsdPair V r) (k : ℕ) (hk : k < p.walkLen)
    (j : ℕ) (hjk : j < k)
    (hjk_eq : p.walk.vertices ⟨j, Nat.lt_succ_of_lt (hjk.trans hk)⟩ =
      p.walk.vertices ⟨k, Nat.lt_succ_of_lt hk⟩)
    (hno : ∀ i < k, ¬ badEventAt p i) :
    (badScenario2 p k hk j hjk hjk_eq hno).weight A = - p.weight A := by
  let acute_c := subWalkCycle p.walk hjk hk hjk_eq
  let hsimple := subWalkCycle_isSimpleCycle hk hjk hjk_eq hno
  let hdisj := disjoint_support_subWalkCycle hk hjk hjk_eq hno hsimple
  rw [badScenario2, WalkLsdPair.weight_mk', LinearSubdigraph.cycleCount_insert hdisj,
    LinearSubdigraph.weight_insert A hdisj, cycleWeight_toConcreteCycle A acute_c hsimple,
    pow_succ, WalkLsdPair.weight_def]
  calc
    (-1 : K) ^ p.lsd.cycleCount * -1 * (exciseWalk p.walk hjk hk hjk_eq).weight A *
        (acute_c.weight A * p.lsd.weight A)
      = -((-1 : K) ^ p.lsd.cycleCount *
          ((exciseWalk p.walk hjk hk hjk_eq).weight A * acute_c.weight A) *
          p.lsd.weight A) := by ring
    _ = -((-1 : K) ^ p.lsd.cycleCount * p.walk.weight A * p.lsd.weight A) := by
          rw [exciseWalk_weight]

private lemma badScenario2_minBad {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
    (p : WalkLsdPair V r) (k : ℕ) (hk : k < p.walkLen) (j : ℕ) (hjk : j < k)
    (hjk_eq : p.walk.vertices ⟨j, Nat.lt_succ_of_lt (hjk.trans hk)⟩ =
      p.walk.vertices ⟨k, Nat.lt_succ_of_lt hk⟩)
    (hno : ∀ i < k, ¬ badEventAt p i) :
    let p' := badScenario2 p k hk j hjk hjk_eq hno
    (∀ i < j, ¬ badEventAt p' i) ∧
      badEventAt p' j ∧
      p'.walk.vertices ⟨j, by rw [badScenario2_walkLen]; omega⟩ ∈ p'.lsd.vertices := by
  dsimp only
  let acute_c := subWalkCycle p.walk hjk hk hjk_eq
  let hsimple := subWalkCycle_isSimpleCycle hk hjk hjk_eq hno
  let b := acute_c.toConcreteCycle hsimple
  let hdisj := disjoint_support_subWalkCycle hk hjk hjk_eq hno hsimple
  let p' := badScenario2 p k hk j hjk hjk_eq hno
  have hp'len : p'.walkLen = p.walkLen - (k - j) := rfl
  have hp'walk : ∀ {t : ℕ} (ht1 : t < p'.walkLen + 1) (ht2 : t < p.walkLen - (k - j) + 1),
      p'.walk.vertices ⟨t, ht1⟩ = (exciseWalk p.walk hjk hk hjk_eq).vertices ⟨t, ht2⟩ :=
    fun _ _ ↦ rfl
  have hno' : ∀ i < j, ¬ badEventAt p' i := by
    intro i hi hbad
    rcases hbad with ⟨hi', hmem' | ⟨⟨l, hl⟩, heq⟩⟩
    · have hi'_val : i < p.walkLen - (k - j) := hp'len ▸ hi'
      have hiv : p'.walk.vertices ⟨i, Nat.lt_succ_of_lt hi'⟩ =
          p.walk.vertices ⟨i, Nat.lt_succ_of_lt ((hi.trans hjk).trans hk)⟩ := by
        rw [hp'walk _ (by omega), exciseWalk_vertices_le _ _ _ _ (le_of_lt hi)]
      rw [hiv, badScenario2_lsd, LinearSubdigraph.vertices_insert] at hmem'
      rcases Finset.mem_union.mp hmem' with hb | hlsd
      · rw [support_toConcreteCycle, Finset.mem_image] at hb
        obtain ⟨t, _, ht⟩ := hb
        have htl : t.1 < k - j := t.2
        rw [subWalkCycle_vertices] at ht
        simp only [Fin.val_castSucc] at ht
        have hlt1 : i < k := hi.trans hjk
        have hlt2 : j + t.1 < k := by omega
        have heqi := badEventAt_min_inj hk hno hlt1 hlt2 ht.symm
        omega
      · exact badEventAt_min_notMem hk hno (hi.trans hjk) hlsd
    · have hi'_val : i < p.walkLen - (k - j) := hp'len ▸ hi'
      have hli : l < k := (hl.trans hi).trans hjk
      have hik : i < k := hi.trans hjk
      have hlv : p'.walk.vertices ⟨l, Nat.lt_succ_of_lt (hl.trans hi')⟩ =
          p.walk.vertices ⟨l, Nat.lt_succ_of_lt (hli.trans hk)⟩ := by
        rw [hp'walk _ (by omega), exciseWalk_vertices_le _ _ _ _ (le_of_lt (hl.trans hi))]
      have hiv : p'.walk.vertices ⟨i, Nat.lt_succ_of_lt hi'⟩ =
          p.walk.vertices ⟨i, Nat.lt_succ_of_lt (hik.trans hk)⟩ := by
        rw [hp'walk _ (by omega), exciseWalk_vertices_le _ _ _ _ (le_of_lt hi)]
      rw [hlv, hiv] at heq
      have hle := badEventAt_min_inj hk hno hli hik heq
      omega
  have hj_len : j < p'.walkLen := by
    rw [hp'len]
    omega
  have hj_mem : p'.walk.vertices ⟨j, by rw [badScenario2_walkLen]; omega⟩ ∈ p'.lsd.vertices := by
    rw [hp'walk _ (by omega), exciseWalk_vertices_le _ _ _ _ le_rfl, badScenario2_lsd,
      LinearSubdigraph.vertices_insert, Finset.mem_union]
    refine Or.inl ?_
    have h0 : p.walk.vertices ⟨j, Nat.lt_succ_of_lt (hjk.trans hk)⟩ = acute_c.vertices 0 := by
      simp [acute_c, subWalkCycle_vertices]
    rw [h0]
    exact vertices_zero_mem_support_toConcreteCycle acute_c hsimple
  exact ⟨hno', ⟨hj_len, Or.inl hj_mem⟩, hj_mem⟩

private noncomputable def badInvolutionFun {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
    (p : WalkLsdPair V r) (hp : p.IsBad) : WalkLsdPair V r :=
  have hex : ∃ k, badEventAt p k := badEventAt_exists_of_isBad hp
  let k := Nat.find hex
  have hspec : badEventAt p k := Nat.find_spec hex
  have hk : k < p.walkLen := hspec.1
  if hy : p.walk.vertices ⟨k, Nat.lt_succ_of_lt hk⟩ ∈ p.lsd.vertices then
    badScenario1 p k hk hy
  else
    have hj_ex : ∃ j : Fin k, p.walk.vertices ⟨j.1, Nat.lt_succ_of_lt (j.2.trans hk)⟩ =
        p.walk.vertices ⟨k, Nat.lt_succ_of_lt hk⟩ :=
      hspec.2.resolve_left hy
    let j := Classical.choose hj_ex
    badScenario2 p k hk j.1 j.2 (Classical.choose_spec hj_ex)
      (fun _ hi ↦ Nat.find_min hex hi)

private lemma badInvolutionFun_isBad {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
    (p : WalkLsdPair V r) (hp : p.IsBad) : (badInvolutionFun p hp).IsBad := by
  rw [badInvolutionFun]
  dsimp only
  set hex := badEventAt_exists_of_isBad hp
  set k := Nat.find hex
  set hspec := Nat.find_spec hex
  set hk := hspec.1
  split_ifs with hy
  · have hmin := (badScenario1_minBad p k hk hy (fun _ hi ↦ Nat.find_min hex hi)).2.1
    exact isBad_of_badEventAt hmin
  · set hj_ex := hspec.2.resolve_left hy
    set j := Classical.choose hj_ex
    have hmin := (badScenario2_minBad p k hk j.1 j.2 (Classical.choose_spec hj_ex)
      (fun _ hi ↦ Nat.find_min hex hi)).2.1
    exact isBad_of_badEventAt hmin

/-- The sign-reversing, fixed-point-free involution on BAD pairs in `WalkLsdPair V r`. -/
noncomputable def badInvolution (V : Type*) [Fintype V] [DecidableEq V] (r : ℕ) :
    { p : WalkLsdPair V r // p.IsBad } → { p : WalkLsdPair V r // p.IsBad } :=
  fun p ↦ ⟨badInvolutionFun p.1 p.2, badInvolutionFun_isBad p.1 p.2⟩

private lemma toConcreteCycle_congr_cast {V : Type*} [DecidableEq V] {m n : ℕ} (h : m = n)
    {c₁ : ClosedWalk V m} {c₂ : ClosedWalk V n} (hc : h ▸ c₁ = c₂)
    (h1 : c₁.IsSimpleCycle) (h2 : c₂.IsSimpleCycle) :
    c₁.toConcreteCycle h1 = c₂.toConcreteCycle h2 := by
  subst h
  subst hc
  rfl

private lemma badScenario2_of_badScenario1 {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
    (p : WalkLsdPair V r) (k : ℕ) (hk : k < p.walkLen)
    (hy : p.walk.vertices ⟨k, Nat.lt_succ_of_lt hk⟩ ∈ p.lsd.vertices)
    (hno : ∀ i < k, ¬ badEventAt p i) :
    let q := cycleLength (cycleAtVertex p.lsd _ hy)
    let p' := badScenario1 p k hk hy
    have hmin := badScenario1_minBad p k hk hy hno
    badScenario2 p' (k + q) (by rw [badScenario1_walkLen]; omega) k
      (by have := one_le_cycleLength (cycleAtVertex p.lsd _ hy); omega) hmin.2.2.2 hmin.1 = p := by
  dsimp only
  let y := p.walk.vertices ⟨k, Nat.lt_succ_of_lt hk⟩
  let b := cycleAtVertex p.lsd y hy
  let q := cycleLength b
  let w := concreteCycleToClosedWalk b y (mem_support_cycleAtVertex p.lsd y hy)
  let p' := badScenario1 p k hk hy
  have hp'len : p'.walkLen = p.walkLen + q := rfl
  have hp'walk : ∀ {t : ℕ} (ht1 : t < p'.walkLen + 1) (ht2 : t < p.walkLen + q + 1),
      p'.walk.vertices ⟨t, ht1⟩ = (spliceWalk p.walk k hk (one_le_cycleLength b) w).vertices
        ⟨t, ht2⟩ := fun _ _ ↦ rfl
  have hmem : b ∈ p.lsd.cycles := cycleAtVertex_mem p.lsd y hy
  have hw0 : w.vertices 0 = y := concreteCycleToClosedWalk_vertices_zero b y _
  have hmin := badScenario1_minBad p k hk hy hno
  have hqpos : 1 ≤ q := one_le_cycleLength b
  have hk' : k + q < p'.walkLen := by rw [hp'len]; omega
  have hjk' : k < k + q := by omega
  have hlen_sub : k + q - k = cycleLength b := Nat.add_sub_cancel_left k q
  have hsub_eq : hlen_sub ▸ subWalkCycle p'.walk hjk' hk' hmin.2.2.2 = w := by
    refine cast_closedWalk_ext hlen_sub _ w fun t ht ↦ ?_
    rw [subWalkCycle_vertices, hp'walk _ (by omega),
      spliceWalk_vertices_mid _ _ _ _ _ hw0 (by omega) (by omega)]
    simp only [Nat.add_sub_cancel_left]
  have hb_eq : (subWalkCycle p'.walk hjk' hk' hmin.2.2.2).toConcreteCycle
      (subWalkCycle_isSimpleCycle hk' hjk' hmin.2.2.2 hmin.1) = b :=
    (toConcreteCycle_congr_cast hlen_sub hsub_eq _
      (concreteCycleToClosedWalk_isSimpleCycle b y
        (mem_support_cycleAtVertex p.lsd y hy))).trans
      (toConcreteCycle_concreteCycleToClosedWalk b y (mem_support_cycleAtVertex p.lsd y hy))
  have hlsd : (badScenario2 p' (k + q) hk' k hjk' hmin.2.2.2 hmin.1).lsd = p.lsd := by
    apply LinearSubdigraph.ext
    change Insert.insert ((subWalkCycle p'.walk hjk' hk' hmin.2.2.2).toConcreteCycle
      (subWalkCycle_isSimpleCycle hk' hjk' hmin.2.2.2 hmin.1)) p'.lsd.cycles = p.lsd.cycles
    rw [hb_eq]
    change Insert.insert b (p.lsd.erase b).cycles = p.lsd.cycles
    rw [LinearSubdigraph.cycles_erase, Finset.insert_erase hmem]
  have hlen : (badScenario2 p' (k + q) hk' k hjk' hmin.2.2.2 hmin.1).walkLen = p.walkLen := by
    change p'.walkLen - (k + q - k) = p.walkLen
    rw [hp'len]
    omega
  refine WalkLsdPair.ext hlen ?_ hlsd
  refine cast_closedWalk_ext hlen _ p.walk fun t ht ↦ ?_
  have ht' : t < p'.walkLen - (k + q - k) + 1 := by
    rw [hp'len]
    omega
  change (exciseWalk p'.walk hjk' hk' hmin.2.2.2).vertices ⟨t, ht'⟩ =
    p.walk.vertices ⟨t, ht⟩
  by_cases htk : t ≤ k
  · rw [exciseWalk_vertices_le _ _ _ _ htk, hp'walk _ (by omega),
      spliceWalk_vertices_le _ _ _ _ _ htk]
  · rw [exciseWalk_vertices_ge _ _ _ _ (by omega) ht', hp'walk _ (by omega),
      spliceWalk_vertices_ge _ _ _ _ _ hw0 (by omega) (by omega)]
    have hsub : t + (k + q - k) - cycleLength b = t := by
      change t + (k + cycleLength b - k) - cycleLength b = t
      omega
    simp_rw [hsub]

private lemma badScenario1_of_badScenario2 {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
    (p : WalkLsdPair V r) (k : ℕ) (hk : k < p.walkLen) (j : ℕ) (hjk : j < k)
    (hjk_eq : p.walk.vertices ⟨j, Nat.lt_succ_of_lt (hjk.trans hk)⟩ =
      p.walk.vertices ⟨k, Nat.lt_succ_of_lt hk⟩)
    (hno : ∀ i < k, ¬ badEventAt p i) :
    let p' := badScenario2 p k hk j hjk hjk_eq hno
    have hmin := badScenario2_minBad p k hk j hjk hjk_eq hno
    badScenario1 p' j (by rw [badScenario2_walkLen]; omega) hmin.2.2 = p := by
  dsimp only
  let acute_c := subWalkCycle p.walk hjk hk hjk_eq
  let hsimple := subWalkCycle_isSimpleCycle hk hjk hjk_eq hno
  let b := acute_c.toConcreteCycle hsimple
  let hdisj := disjoint_support_subWalkCycle hk hjk hjk_eq hno hsimple
  let p' := badScenario2 p k hk j hjk hjk_eq hno
  have hp'len : p'.walkLen = p.walkLen - (k - j) := rfl
  have hp'walk : ∀ {t : ℕ} (ht1 : t < p'.walkLen + 1) (ht2 : t < p.walkLen - (k - j) + 1),
      p'.walk.vertices ⟨t, ht1⟩ = (exciseWalk p.walk hjk hk hjk_eq).vertices ⟨t, ht2⟩ :=
    fun _ _ ↦ rfl
  have hmin := badScenario2_minBad p k hk j hjk hjk_eq hno
  have hj' : j < p'.walkLen := by rw [hp'len]; omega
  have hb_in : b ∈ p'.lsd.cycles := by
    rw [badScenario2_lsd, LinearSubdigraph.cycles_insert]
    exact Finset.mem_insert_self b _
  have hv_in : p'.walk.vertices ⟨j, Nat.lt_succ_of_lt hj'⟩ ∈ b.support := by
    rw [hp'walk _ (by omega), exciseWalk_vertices_le _ _ _ _ le_rfl]
    have h0 : p.walk.vertices ⟨j, Nat.lt_succ_of_lt (hjk.trans hk)⟩ = acute_c.vertices 0 := by
      simp [acute_c, subWalkCycle_vertices]
    rw [h0]
    exact vertices_zero_mem_support_toConcreteCycle acute_c hsimple
  have hb_lookup : cycleAtVertex p'.lsd (p'.walk.vertices ⟨j, Nat.lt_succ_of_lt hj'⟩)
      hmin.2.2 = b :=
    (eq_cycleAtVertex p'.lsd _ hmin.2.2 hb_in hv_in).symm
  have hlsd : (badScenario1 p' j hj' hmin.2.2).lsd = p.lsd := by
    rw [badScenario1_lsd, hb_lookup, badScenario2_lsd]
    refine LinearSubdigraph.ext ?_
    rw [LinearSubdigraph.cycles_erase, LinearSubdigraph.cycles_insert,
      Finset.erase_insert (LinearSubdigraph.notMem_cycles_of_disjoint hdisj)]
  have hqlen : cycleLength (cycleAtVertex p'.lsd
      (p'.walk.vertices ⟨j, Nat.lt_succ_of_lt hj'⟩) hmin.2.2) = k - j := by
    rw [hb_lookup, cycleLength_toConcreteCycle]
  have hlen : (badScenario1 p' j hj' hmin.2.2).walkLen = p.walkLen := by
    change p'.walkLen + cycleLength (cycleAtVertex p'.lsd _ hmin.2.2) = p.walkLen
    rw [hqlen, hp'len]
    omega
  refine WalkLsdPair.ext hlen ?_ hlsd
  let b' := cycleAtVertex p'.lsd (p'.walk.vertices ⟨j, Nat.lt_succ_of_lt hj'⟩) hmin.2.2
  let w' := concreteCycleToClosedWalk b' (p'.walk.vertices ⟨j, Nat.lt_succ_of_lt hj'⟩)
    (mem_support_cycleAtVertex p'.lsd _ hmin.2.2)
  have hw'0 : w'.vertices 0 = p'.walk.vertices ⟨j, Nat.lt_succ_of_lt hj'⟩ :=
    concreteCycleToClosedWalk_vertices_zero b' _ _
  have hw'_eq : ∀ {s : ℕ} (hs : s < k - j + 1),
      w'.vertices ⟨s, hqlen ▸ hs⟩ = acute_c.vertices ⟨s, hs⟩ := by
    intro s hs
    have h0_mem : acute_c.vertices 0 ∈ b.support :=
      vertices_zero_mem_support_toConcreteCycle acute_c hsimple
    have hcast_eq : cycleLength_toConcreteCycle acute_c hsimple ▸
        concreteCycleToClosedWalk b (acute_c.vertices 0) h0_mem = acute_c :=
      concreteCycleToClosedWalk_toConcreteCycle acute_c hsimple h0_mem
    have h_to_acute := congrArg (fun (z : ClosedWalk V (k - j)) ↦ z.vertices ⟨s, hs⟩) hcast_eq
    rw [vertices_cast_closedWalk] at h_to_acute
    have hv_eq : p'.walk.vertices ⟨j, Nat.lt_succ_of_lt hj'⟩ = acute_c.vertices 0 := by
      rw [hp'walk _ (by omega), exciseWalk_vertices_le _ _ _ _ le_rfl]
      simp [acute_c, subWalkCycle_vertices]
    have hcomp : ∀ (b1 b2 : Equiv.Perm.ConcreteCycle V) (hb12 : b1 = b2)
        (v1 v2 : V) (hv12 : v1 = v2) (hv1 : v1 ∈ b1.support) (hv2 : v2 ∈ b2.support)
        (hlen1 : cycleLength b1 = k - j) (hlen2 : cycleLength b2 = k - j),
        (concreteCycleToClosedWalk b1 v1 hv1).vertices ⟨s, hlen1 ▸ hs⟩ =
          (concreteCycleToClosedWalk b2 v2 hv2).vertices ⟨s, hlen2 ▸ hs⟩ := by
      rintro b1 _ rfl v1 _ rfl hv1 hv2 _ _
      rfl
    have hcomp' := hcomp b' b hb_lookup _ _ hv_eq
      (mem_support_cycleAtVertex p'.lsd _ hmin.2.2) h0_mem
      hqlen (cycleLength_toConcreteCycle acute_c hsimple)
    exact hcomp'.trans h_to_acute
  refine cast_closedWalk_ext hlen _ p.walk fun t ht ↦ ?_
  have hcb : cycleLength b' = k - j := hqlen
  have hqpos : 1 ≤ cycleLength b' := one_le_cycleLength b'
  have ht' : t < p'.walkLen + cycleLength b' + 1 := by
    rw [hp'len, hcb]
    omega
  change (spliceWalk p'.walk j hj' (one_le_cycleLength b') w').vertices ⟨t, ht'⟩ =
    p.walk.vertices ⟨t, ht⟩
  by_cases htj : t ≤ j
  · rw [spliceWalk_vertices_le _ _ _ _ _ htj, hp'walk _ (by omega),
      exciseWalk_vertices_le _ _ _ _ htj]
  · by_cases htk : t ≤ k
    · rw [spliceWalk_vertices_mid _ _ _ _ _ hw'0 (by omega) (by rw [hcb]; omega),
        hw'_eq (by omega), subWalkCycle_vertices]
      have hadd : j + (t - j) = t := by omega
      simp_rw [hadd]
    · rw [spliceWalk_vertices_ge _ _ _ _ _ hw'0 (by rw [hcb]; omega) ht',
        hp'walk _ (by omega), exciseWalk_vertices_ge _ _ _ _ (by omega) (by omega)]
      have hadd : t - cycleLength b' + (k - j) = t := by rw [hcb]; omega
      simp_rw [hadd]

private lemma badScenario2_congr {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
    (p : WalkLsdPair V r) {k₁ k₂ : ℕ} (hk_eq : k₁ = k₂)
    (hk₁ : k₁ < p.walkLen) (hk₂ : k₂ < p.walkLen)
    {j₁ j₂ : ℕ} (hj_eq : j₁ = j₂)
    (hjk₁ : j₁ < k₁) (hjk₂ : j₂ < k₂)
    (heq₁ : p.walk.vertices ⟨j₁, Nat.lt_succ_of_lt (hjk₁.trans hk₁)⟩ =
      p.walk.vertices ⟨k₁, Nat.lt_succ_of_lt hk₁⟩)
    (heq₂ : p.walk.vertices ⟨j₂, Nat.lt_succ_of_lt (hjk₂.trans hk₂)⟩ =
      p.walk.vertices ⟨k₂, Nat.lt_succ_of_lt hk₂⟩)
    (hno₁ : ∀ i < k₁, ¬ badEventAt p i) (hno₂ : ∀ i < k₂, ¬ badEventAt p i) :
    badScenario2 p k₁ hk₁ j₁ hjk₁ heq₁ hno₁ = badScenario2 p k₂ hk₂ j₂ hjk₂ heq₂ hno₂ := by
  subst hk_eq
  subst hj_eq
  rfl

private lemma badScenario1_congr {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
    (p : WalkLsdPair V r) {k₁ k₂ : ℕ} (hk_eq : k₁ = k₂)
    (hk₁ : k₁ < p.walkLen) (hk₂ : k₂ < p.walkLen)
    (hy₁ : p.walk.vertices ⟨k₁, Nat.lt_succ_of_lt hk₁⟩ ∈ p.lsd.vertices)
    (hy₂ : p.walk.vertices ⟨k₂, Nat.lt_succ_of_lt hk₂⟩ ∈ p.lsd.vertices) :
    badScenario1 p k₁ hk₁ hy₁ = badScenario1 p k₂ hk₂ hy₂ := by
  subst hk_eq
  rfl

/-- Applying `badInvolution` twice returns the original BAD pair. -/
theorem badInvolution_involutive (V : Type*) [Fintype V] [DecidableEq V] (r : ℕ) :
    Function.Involutive (badInvolution V r) := by
  rintro ⟨p, hp⟩
  refine Subtype.ext ?_
  change badInvolutionFun (badInvolutionFun p hp) (badInvolutionFun_isBad p hp) = p
  have hstep : ∀ {q₁ q₂ : WalkLsdPair V r} (_hq : q₁ = q₂) (h1 : q₁.IsBad) (h2 : q₂.IsBad),
      badInvolutionFun q₁ h1 = badInvolutionFun q₂ h2 := by
    rintro q₁ _ rfl _ _
    rfl
  set hex := badEventAt_exists_of_isBad hp
  set k := Nat.find hex
  set hspec := Nat.find_spec hex
  set hk := hspec.1
  have hno : ∀ i < k, ¬ badEventAt p i := fun _ hi ↦ Nat.find_min hex hi
  by_cases hy : p.walk.vertices ⟨k, Nat.lt_succ_of_lt hk⟩ ∈ p.lsd.vertices
  · let q := cycleLength (cycleAtVertex p.lsd _ hy)
    let p' := badScenario1 p k hk hy
    have hp'_eq : badInvolutionFun p hp = p' := by
      rw [badInvolutionFun]
      dsimp only
      split_ifs with h
      · rfl
      · exact (h hy).elim
    have hp'bad : p'.IsBad := isBad_of_badEventAt (badScenario1_minBad p k hk hy hno).2.1
    refine (hstep hp'_eq (badInvolutionFun_isBad p hp) hp'bad).trans ?_
    rw [badInvolutionFun]
    dsimp only
    have hmin := badScenario1_minBad p k hk hy hno
    have hfind' : Nat.find (badEventAt_exists_of_isBad hp'bad) = k + q := by
      rw [Nat.find_eq_iff]
      exact ⟨hmin.2.1, hmin.1⟩
    set hex' := badEventAt_exists_of_isBad hp'bad
    set k' := Nat.find hex'
    set hspec' := Nat.find_spec hex'
    set hk' := hspec'.1
    have hfin_k' : (⟨k', Nat.lt_succ_of_lt hk'⟩ : Fin (p'.walkLen + 1)) =
        ⟨k + q, by rw [badScenario1_walkLen]; omega⟩ := Fin.ext hfind'
    have hnot' : p'.walk.vertices ⟨k', Nat.lt_succ_of_lt hk'⟩ ∉ p'.lsd.vertices := by
      rw [hfin_k']
      exact hmin.2.2.1
    split_ifs with hbad'
    · exact (hnot' hbad').elim
    set hj_ex' := hspec'.2.resolve_left hnot'
    set j' := Classical.choose hj_ex'
    have hj'_eq : j'.1 = k := by
      have hno' : ∀ i < k', ¬ badEventAt p' i := fun _ hi ↦ Nat.find_min hex' hi
      have hlt_k : k < k' := by
        rw [hfind']
        have := one_le_cycleLength (cycleAtVertex p.lsd _ hy)
        omega
      have heq1 : p'.walk.vertices ⟨j'.1, Nat.lt_succ_of_lt (j'.2.trans hk')⟩ =
          p'.walk.vertices ⟨k', Nat.lt_succ_of_lt hk'⟩ := Classical.choose_spec hj_ex'
      have heq2 : p'.walk.vertices ⟨k, Nat.lt_succ_of_lt (hlt_k.trans hk')⟩ =
          p'.walk.vertices ⟨k', Nat.lt_succ_of_lt hk'⟩ := by
        rw [hfin_k']
        exact hmin.2.2.2
      exact badEventAt_min_inj hk' hno' j'.2 hlt_k (heq1.trans heq2.symm)
    have hback := badScenario2_of_badScenario1 p k hk hy hno
    have hcong : badScenario2 p' k' hk' j'.1 j'.2 (Classical.choose_spec hj_ex')
        (fun _ hi ↦ Nat.find_min hex' hi) =
        badScenario2 p' (k + q) (by rw [badScenario1_walkLen]; omega) k
          (by have := one_le_cycleLength (cycleAtVertex p.lsd _ hy); omega) hmin.2.2.2 hmin.1 :=
      badScenario2_congr p' hfind' hk' _ hj'_eq j'.2 _ _ _ _ _
    exact hcong.trans hback
  · set hj_ex := hspec.2.resolve_left hy
    set j := Classical.choose hj_ex
    let p' := badScenario2 p k hk j.1 j.2 (Classical.choose_spec hj_ex) hno
    have hp'_eq : badInvolutionFun p hp = p' := by
      rw [badInvolutionFun]
      dsimp only
      split_ifs with h
      · exact (hy h).elim
      · rfl
    have hp'bad : p'.IsBad :=
      isBad_of_badEventAt (badScenario2_minBad p k hk j.1 j.2 (Classical.choose_spec hj_ex) hno).2.1
    refine (hstep hp'_eq (badInvolutionFun_isBad p hp) hp'bad).trans ?_
    rw [badInvolutionFun]
    dsimp only
    have hmin := badScenario2_minBad p k hk j.1 j.2 (Classical.choose_spec hj_ex) hno
    have hfind' : Nat.find (badEventAt_exists_of_isBad hp'bad) = j.1 := by
      rw [Nat.find_eq_iff]
      exact ⟨hmin.2.1, hmin.1⟩
    set hex' := badEventAt_exists_of_isBad hp'bad
    set k' := Nat.find hex'
    set hk' := (Nat.find_spec hex').1
    have hfin_k' : (⟨k', Nat.lt_succ_of_lt hk'⟩ : Fin (p'.walkLen + 1)) =
        ⟨j.1, by rw [badScenario2_walkLen]; omega⟩ := Fin.ext hfind'
    have hy' : p'.walk.vertices ⟨k', Nat.lt_succ_of_lt hk'⟩ ∈ p'.lsd.vertices := by
      rw [hfin_k']
      exact hmin.2.2
    split_ifs with hgood'
    · have hback := badScenario1_of_badScenario2 p k hk j.1 j.2 (Classical.choose_spec hj_ex) hno
      have hcong : badScenario1 p' k' hk' hgood' =
          badScenario1 p' j.1 (by rw [badScenario2_walkLen]; omega) hmin.2.2 :=
        badScenario1_congr p' hfind' hk' _ hgood' hmin.2.2
      exact hcong.trans hback
    · exact (hgood' hy').elim

/-- Every BAD pair is mapped by `badInvolution` to a strictly different BAD pair. -/
theorem badInvolution_ne (V : Type*) [Fintype V] [DecidableEq V] (r : ℕ)
    (p : { p : WalkLsdPair V r // p.IsBad }) : badInvolution V r p ≠ p := by
  intro heq
  have hlen := congrArg (fun q : { p : WalkLsdPair V r // p.IsBad } ↦ q.1.walkLen) heq
  dsimp only [badInvolution] at hlen
  rw [badInvolutionFun] at hlen
  dsimp only at hlen
  set hex := badEventAt_exists_of_isBad p.2
  set k := Nat.find hex
  set hspec := Nat.find_spec hex
  set hk := hspec.1
  split_ifs at hlen with hy
  · rw [badScenario1_walkLen] at hlen
    have hpos := one_le_cycleLength (cycleAtVertex p.1.lsd _ hy)
    omega
  · set hj_ex := hspec.2.resolve_left hy
    set j := Classical.choose hj_ex
    rw [badScenario2_walkLen] at hlen
    have hjlt : j.1 < k := j.2
    omega

/-- `badInvolution` reverses the signed weight of every BAD pair. -/
theorem weight_badInvolution {V K : Type*} [Fintype V] [DecidableEq V] [CommRing K]
    (A : Matrix V V K) (r : ℕ) (p : { p : WalkLsdPair V r // p.IsBad }) :
    (badInvolution V r p).1.weight A = - p.1.weight A := by
  dsimp only [badInvolution]
  rw [badInvolutionFun]
  dsimp only
  set hex := badEventAt_exists_of_isBad p.2
  set k := Nat.find hex
  set hspec := Nat.find_spec hex
  set hk := hspec.1
  split_ifs with hy
  · exact badScenario1_weight A p.1 k hk hy
  · set hj_ex := hspec.2.resolve_left hy
    set j := Classical.choose hj_ex
    exact badScenario2_weight A p.1 k hk j.1 j.2 (Classical.choose_spec hj_ex)
      (fun _ hi ↦ Nat.find_min hex hi)

/-- The signed weights of all BAD pairs in `WalkLsdPair V r` cancel to zero. -/
theorem sum_badPairs_eq_zero {V K : Type*} [Fintype V] [DecidableEq V] [CommRing K]
    (A : Matrix V V K) (r : ℕ) :
    ∑ p ∈ Finset.univ.filter (fun p : WalkLsdPair V r ↦ p.IsBad), p.weight A = 0 := by
  refine Finset.sum_involution
    (g := fun p hp ↦ (badInvolution V r ⟨p, (Finset.mem_filter.mp hp).2⟩).1) ?_ ?_ ?_ ?_
  · intro p hp
    rw [weight_badInvolution A r ⟨p, (Finset.mem_filter.mp hp).2⟩, add_neg_cancel]
  · intro p hp _ heq
    exact badInvolution_ne V r ⟨p, (Finset.mem_filter.mp hp).2⟩ (Subtype.ext heq)
  · intro p hp
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (badInvolution V r ⟨p, (Finset.mem_filter.mp hp).2⟩).2⟩
  · intro p hp
    have hinv := badInvolution_involutive V r ⟨p, (Finset.mem_filter.mp hp).2⟩
    exact congrArg Subtype.val hinv

end Papers.arxiv_2511_06689
