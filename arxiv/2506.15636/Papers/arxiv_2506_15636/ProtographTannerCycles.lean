module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenta Kasai, "Quantum Error Correction
   Exploiting Degeneracy to Approach the Hashing Bound", arXiv:2506.15636,
   https://arxiv.org/abs/2506.15636, DOI: https://doi.org/10.1109/tit.2026.3747884. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_15636.ProtographCycles

/-!
# Protograph Tanner Cycles and $L \times L$ UTCBC Submatrices

Tanner-cycle structure of unavoidable totally closed block cycles (UTCBCs) and $L \times L$ cycle
submatrices for `arXiv:2506.15636` (Section IV.A second half, `main.tex:1150–1379`):
Requirement 2 (`composedFuncSet`, `IsPairwiseDisjointPermSet`, Erratum 2 counterexample,
`HasDistinctUTCBCRows` / `HasDistinctUTCBCRowsZ`, and girth $\ge 2L$ implications), Theorem 4
(`utcbcColEmbedX`, `utcbcRowEmbedZ`, `utcbcRowSumEmbedZ`, `antiDiagPermMatrix`,
`submatrix_protographPermArrayZ_utcbc`, `submatrix_protographPermArrayX_utcbc`,
`utcbcTannerWalkZ`, `utcbcTannerWalkX`), and Example `\label{023404_18May25}`.
-/

public section
namespace Papers.arxiv_2506_15636
open Matrix

/-! ### 1. Requirement 2, Erratum 2, Distinct UTCBC Rows, and Girth $\ge 2L$ Implication -/

/-- Set $\mathcal{H} = \{f_{\ell-k} \circ g_{-(\ell-j)} \mid 0 \le \ell < m,\ 0 \le j < J,\
0 \le k < 3\}$ of composed permutations in Requirement 2. -/
def composedFuncSet (J : ℕ) {m P : ℕ} (f g : ZMod m → Equiv.Perm (ZMod P)) :
    Set (Equiv.Perm (ZMod P)) :=
  {h | ∃ (ℓ : ZMod m) (j : Fin J) (k : Fin 3),
    h = f (ℓ - (k.val : ZMod m)) * g (-(ℓ - (j.val : ZMod m)))}

@[simp, grind =] theorem mem_composedFuncSet_iff (J : ℕ) {m P : ℕ}
    (f g : ZMod m → Equiv.Perm (ZMod P)) (h : Equiv.Perm (ZMod P)) :
    h ∈ composedFuncSet J f g ↔ ∃ (ℓ : ZMod m) (j : Fin J) (k : Fin 3),
      h = f (ℓ - (k.val : ZMod m)) * g (-(ℓ - (j.val : ZMod m))) := by rfl

/-- Pairwise pointwise disjointness (`h x ≠ h' x` for distinct `h, h' ∈ S`,
`\eqref{163532_15Feb25}`). -/
def IsPairwiseDisjointPermSet {P : ℕ} (S : Set (Equiv.Perm (ZMod P))) : Prop :=
  S.Pairwise fun h h' ↦ ∀ x : ZMod P, h x ≠ h' x

@[grind =] theorem isPairwiseDisjointPermSet_iff {P : ℕ} (S : Set (Equiv.Perm (ZMod P))) :
    IsPairwiseDisjointPermSet S ↔ S.Pairwise fun h h' ↦ ∀ x : ZMod P, h x ≠ h' x := by rfl

/-- **Erratum 2 Disproof**: for $m \ge 2$, choosing $f_\ell = g_\ell = \mathrm{id}$ satisfies
`IsOrthogonalProtographPair 2` and `IsPairwiseDisjointPermSet (composedFuncSet 2 f g)` vacuously
(`composedFuncSet 2 f g = {1}`), yet $\hat{H}_Z$ has girth $4$ and only $2 < 2m$ active check rows
on $\underline{h}_{0,0}$. -/
theorem erratum2_composedFuncSet_singleton_and_girth_four {m P : ℕ} (hm : 2 ≤ m) :
    let f : ZMod m → Equiv.Perm (ZMod P) := fun _ ↦ 1
    let g : ZMod m → Equiv.Perm (ZMod P) := fun _ ↦ 1
    IsOrthogonalProtographPair 2 f g ∧
      composedFuncSet 2 f g = {1} ∧
      IsPairwiseDisjointPermSet (composedFuncSet 2 f g) ∧
      (tannerGraph (expandPermArray (protographPermArrayZ 2 f g))).egirth = 4 ∧
      Set.ncard {p : Fin 2 × ZMod P | ∃ q, protographRowVecX f g 0 0 q ≠ 0 ∧
        expandPermArray (protographPermArrayZ 2 f g) p q ≠ 0} = 2 := by
  intro f g
  have : Fact (1 < m) := ⟨by omega⟩
  have h01 : (0 : ZMod m) ≠ 1 := zero_ne_one
  have hcs : composedFuncSet 2 f g = {1} := by
    ext h; simp only [mem_composedFuncSet_iff, Set.mem_singleton_iff, f, g, mul_one]
    exact ⟨fun ⟨_, _, _, hh⟩ ↦ hh, fun hh ↦ ⟨0, 0, 0, hh⟩⟩
  refine ⟨(isOrthogonalProtographPair_iff 2 f g).mpr fun _ _ _ ↦ Commute.refl 1, hcs, ?_,
    le_antisymm ?_ (four_le_egirth_tannerGraph _), ?_⟩
  · rw [hcs, isPairwiseDisjointPermSet_iff]; exact Set.pairwise_singleton _ _
  · let cols : Fin 2 → ZMod m ⊕ ZMod m := ![Sum.inl 0, Sum.inl 1]
    have hcols : ∀ t : Fin 2, cols ⟨(t.val + 1) % 2, Nat.mod_lt _ Nat.two_pos⟩ ≠ cols t := by
      intro t; fin_cases t <;> simp [cols, h01, h01.symm]
    have htc : (twoRowBlockCycle (d := 1) (by decide) cols hcols).IsTotallyClosed
        (protographPermArrayZ 2 f g) := by
      rw [BlockCycle.isTotallyClosed_iff, ← inv_eq_one, inv_compositePerm_twoRowBlockCycle]
      ext x; simp [cols, f, g]
    exact htc.isClosed.egirth_le
  · have hset : {p : Fin 2 × ZMod P | ∃ q, protographRowVecX f g 0 0 q ≠ 0 ∧
        expandPermArray (protographPermArrayZ 2 f g) p q ≠ 0} = {(0, 0), (1, 0)} := by
      ext ⟨j, y⟩
      simp only [Set.mem_ofPred, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
      refine ⟨?_, ?_⟩
      · rintro ⟨⟨ℓ | ℓ, x⟩, hx, hy⟩
        · rw [protographRowVecX_apply] at hx
          rw [expandPermArray_ne_zero_iff, protographPermArrayZ_inl] at hy
          simp only [protographRowX_inl, f, g, inv_one, Equiv.Perm.one_apply, ne_eq,
            ite_eq_right_iff, one_ne_zero, imp_false, Classical.not_not] at hx hy
          fin_cases j <;> simp [← hy, hx]
        · rw [protographRowVecX_apply] at hx
          rw [expandPermArray_ne_zero_iff, protographPermArrayZ_inr] at hy
          simp only [protographRowX_inr, f, g, inv_one, Equiv.Perm.one_apply, ne_eq,
            ite_eq_right_iff, one_ne_zero, imp_false, Classical.not_not] at hx hy
          fin_cases j <;> simp [← hy, hx]
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
          exact ⟨(Sum.inl 0, 0), by simp [protographRowVecX_apply, f], by simp [g]⟩
    rw [hset, Set.ncard_pair (fun h ↦ absurd (Prod.mk.inj h).1 (by decide))]

/-- Non-collision condition on active check rows of $\hat{H}_Z$ (`main.tex:1256`): for each
$j \in \{0, 1\}$ and $r \in \mathrm{ZMod}\ P$, $\ell \mapsto g_{-(\ell-j)}^{-1}(f_{\ell-k}^{-1}(r))$
is injective on `ZMod m`. -/
def HasDistinctUTCBCRows {m P : ℕ} (f g : ZMod m → Equiv.Perm (ZMod P)) (k : ZMod m) : Prop :=
  ∀ (j : Fin 2) (r : ZMod P),
    Function.Injective fun ℓ : ZMod m ↦ (g (-(ℓ - (j.val : ZMod m))))⁻¹ ((f (ℓ - k))⁻¹ r)
@[grind =] theorem hasDistinctUTCBCRows_iff {m P : ℕ}
    (f g : ZMod m → Equiv.Perm (ZMod P)) (k : ZMod m) :
    HasDistinctUTCBCRows f g k ↔ ∀ (j : Fin 2) (r : ZMod P),
      Function.Injective fun ℓ : ZMod m ↦ (g (-(ℓ - (j.val : ZMod m))))⁻¹ ((f (ℓ - k))⁻¹ r) := by
  rfl

/-- Equivalence between `HasDistinctUTCBCRows f g k` and pointwise disjointness of the $m$ composed
permutations $\ell \mapsto f_{\ell - k} \circ g_{-(\ell - j)}$ for each $j \in \{0, 1\}$. -/
theorem hasDistinctUTCBCRows_iff_forall_ne {m P : ℕ}
    (f g : ZMod m → Equiv.Perm (ZMod P)) (k : ZMod m) :
    HasDistinctUTCBCRows f g k ↔ ∀ (j : Fin 2) (ℓ₁ ℓ₂ : ZMod m), ℓ₁ ≠ ℓ₂ → ∀ x : ZMod P,
      (f (ℓ₁ - k) * g (-(ℓ₁ - (j.val : ZMod m)))) x ≠
        (f (ℓ₂ - k) * g (-(ℓ₂ - (j.val : ZMod m)))) x := by
  rw [hasDistinctUTCBCRows_iff]
  refine ⟨fun hdist j ℓ₁ ℓ₂ hne x heq ↦ hne (hdist j
      ((f (ℓ₁ - k) * g (-(ℓ₁ - (j.val : ZMod m)))) x) ?_),
    fun hdisj j r ℓ₁ ℓ₂ heq ↦ by_contra fun hne ↦ ?_⟩
  · simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, neg_sub] at heq ⊢
    conv_rhs => rw [heq]
    simp
  · refine hdisj j ℓ₁ ℓ₂ hne ((g (-(ℓ₁ - (j.val : ZMod m))))⁻¹ ((f (ℓ₁ - k))⁻¹ r)) ?_
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
    have heq' : (g (-(ℓ₁ - (j.val : ZMod m)))).symm ((f (ℓ₁ - k)).symm r) =
        (g (-(ℓ₂ - (j.val : ZMod m)))).symm ((f (ℓ₂ - k)).symm r) := heq
    rw [heq', Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- Repaired Requirement 2 sufficiency: if $k \in \{0, 1, 2\}$, the maps
$\ell \mapsto f_{\ell-k} \circ g_{-(\ell-j)}$ are distinct across $\ell$, and
`IsPairwiseDisjointPermSet (composedFuncSet 2 f g)` holds, then `HasDistinctUTCBCRows` holds. -/
theorem hasDistinctUTCBCRows_of_isPairwiseDisjointPermSet {m P : ℕ}
    (f g : ZMod m → Equiv.Perm (ZMod P)) (k₀ : Fin 3)
    (hdistinct : ∀ j : Fin 2, Function.Injective fun ℓ : ZMod m ↦
      f (ℓ - (k₀.val : ZMod m)) * g (-(ℓ - (j.val : ZMod m))))
    (hdisj : IsPairwiseDisjointPermSet (composedFuncSet 2 f g)) :
    HasDistinctUTCBCRows f g (k₀.val : ZMod m) := by
  rw [hasDistinctUTCBCRows_iff_forall_ne]; intro j ℓ₁ ℓ₂ hne
  exact (isPairwiseDisjointPermSet_iff _).mp hdisj
    (by simp only [mem_composedFuncSet_iff]; exact ⟨ℓ₁, j, k₀, rfl⟩)
    (by simp only [mem_composedFuncSet_iff]; exact ⟨ℓ₂, j, k₀, rfl⟩)
    (fun heq ↦ hne (hdistinct j heq))

/-- Dual check-row distinctness predicate on $\hat{H}_X$ for $\hat{H}_Z^{(k)}$. -/
def HasDistinctUTCBCRowsZ {m P : ℕ} (f g : ZMod m → Equiv.Perm (ZMod P)) (k : ZMod m) : Prop :=
  HasDistinctUTCBCRows (dualPermSeq g) (dualPermSeq f) k
theorem hasDistinctUTCBCRowsZ_def {m P : ℕ}
    (f g : ZMod m → Equiv.Perm (ZMod P)) (k : ZMod m) :
    HasDistinctUTCBCRowsZ f g k = HasDistinctUTCBCRows (dualPermSeq g) (dualPermSeq f) k := by rfl
@[grind =] theorem hasDistinctUTCBCRowsZ_iff {m P : ℕ}
    (f g : ZMod m → Equiv.Perm (ZMod P)) (k : ZMod m) :
    HasDistinctUTCBCRowsZ f g k ↔ HasDistinctUTCBCRows (dualPermSeq g) (dualPermSeq f) k := by rfl
@[simp] theorem hasDistinctUTCBCRowsZ_dualPermSeq_iff {m P : ℕ}
    (f g : ZMod m → Equiv.Perm (ZMod P)) (k : ZMod m) :
    HasDistinctUTCBCRowsZ (dualPermSeq g) (dualPermSeq f) k ↔ HasDistinctUTCBCRows f g k := by
  simp [HasDistinctUTCBCRowsZ]

section Coordinates
variable {m P : ℕ}
/-- Left-half active column coordinate $c_{L,\ell} = f_{\ell-k}^{-1}(r)$
(`\eqref{155227_19May25}`). -/
def utcbcColL (f : ZMod m → Equiv.Perm (ZMod P)) (k : ZMod m) (r : ZMod P) (ℓ : ZMod m) :
    ZMod P := (f (ℓ - k))⁻¹ r
@[simp, grind =] theorem utcbcColL_apply (f : ZMod m → Equiv.Perm (ZMod P))
    (k : ZMod m) (r : ZMod P) (ℓ : ZMod m) : utcbcColL f k r ℓ = (f (ℓ - k))⁻¹ r := by rfl
/-- Right-half active column coordinate $c_{R,\ell} = g_{\ell-k}^{-1}(r)$
(`\eqref{233431_18May25}`). -/
def utcbcColR (g : ZMod m → Equiv.Perm (ZMod P)) (k : ZMod m) (r : ZMod P) (ℓ : ZMod m) :
    ZMod P := (g (ℓ - k))⁻¹ r
@[simp, grind =] theorem utcbcColR_apply (g : ZMod m → Equiv.Perm (ZMod P))
    (k : ZMod m) (r : ZMod P) (ℓ : ZMod m) : utcbcColR g k r ℓ = (g (ℓ - k))⁻¹ r := by rfl
/-- Check-row coordinate $r_{j,\ell} = g_{-(\ell-j)}^{-1}(c_{L,\ell})$ (`main.tex:1239`). -/
def utcbcRowL (f g : ZMod m → Equiv.Perm (ZMod P)) (k : ZMod m) (r : ZMod P)
    (j : Fin 2) (ℓ : ZMod m) : ZMod P := (g (-(ℓ - (j.val : ZMod m))))⁻¹ (utcbcColL f k r ℓ)
@[simp, grind =] theorem utcbcRowL_apply (f g : ZMod m → Equiv.Perm (ZMod P))
    (k : ZMod m) (r : ZMod P) (j : Fin 2) (ℓ : ZMod m) :
    utcbcRowL f g k r j ℓ = (g (-(ℓ - (j.val : ZMod m))))⁻¹ ((f (ℓ - k))⁻¹ r) := by rfl
/-- Right check-row coordinate $s_{j,\ell} = f_{-(\ell-j)}^{-1}(c_{R,\ell})$ (`main.tex:1253`). -/
def utcbcRowR (f g : ZMod m → Equiv.Perm (ZMod P)) (k : ZMod m) (r : ZMod P)
    (j : Fin 2) (ℓ : ZMod m) : ZMod P := (f (-(ℓ - (j.val : ZMod m))))⁻¹ (utcbcColR g k r ℓ)
@[simp, grind =] theorem utcbcRowR_apply (f g : ZMod m → Equiv.Perm (ZMod P))
    (k : ZMod m) (r : ZMod P) (j : Fin 2) (ℓ : ZMod m) :
    utcbcRowR f g k r j ℓ = (f (-(ℓ - (j.val : ZMod m))))⁻¹ ((g (ℓ - k))⁻¹ r) := by rfl

/-- Injectivity of `utcbcRowL f g k r j` from `HasDistinctUTCBCRows f g k`. -/
theorem HasDistinctUTCBCRows.utcbcRowL_injective {f g : ZMod m → Equiv.Perm (ZMod P)} {k : ZMod m}
    (hdist : HasDistinctUTCBCRows f g k) (j : Fin 2) (r : ZMod P) :
    Function.Injective (utcbcRowL f g k r j) :=
  (hasDistinctUTCBCRows_iff f g k).mp hdist j r

/-- Row-matching identity $r_{j,\ell} = s_{j, j + k - \ell}$ (`main.tex:1266`) under
`Commute (f (ℓ - k)) (g (j.val - ℓ))`. -/
theorem utcbcRowL_eq_utcbcRowR (f g : ZMod m → Equiv.Perm (ZMod P)) (k : ZMod m) (r : ZMod P)
    (j : Fin 2) (ℓ : ZMod m) (hc : Commute (f (ℓ - k)) (g ((j.val : ZMod m) - ℓ))) :
    utcbcRowL f g k r j ℓ = utcbcRowR f g k r j ((j.val : ZMod m) + k - ℓ) := by
  simp only [utcbcRowL_apply, utcbcRowR_apply, neg_sub]
  rw [show (j.val : ZMod m) - ((j.val : ZMod m) + k - ℓ) = ℓ - k by ring,
    show (j.val : ZMod m) + k - ℓ - k = (j.val : ZMod m) - ℓ by ring]
  exact congr_fun (congr_arg DFunLike.coe (commute_inv_triple hc).1.symm.eq) r
end Coordinates

section TannerWalkHelpers
private def seqWalk {V : Type*} {G : SimpleGraph V} (v : ℕ → V)
    (hadj : ∀ q, G.Adj (v q) (v (q + 1))) (i j : ℕ) (hij : i ≤ j) : G.Walk (v i) (v j) :=
  if h : i = j then SimpleGraph.Walk.nil.copy rfl (congrArg v h)
  else .cons (hadj i) (seqWalk v hadj (i + 1) j (by omega))
termination_by j - i

private lemma seqWalk_length {V : Type*} {G : SimpleGraph V} (v : ℕ → V)
    (hadj : ∀ q, G.Adj (v q) (v (q + 1))) (i j : ℕ) (hij : i ≤ j) :
    (seqWalk v hadj i j hij).length = j - i := by
  rw [seqWalk]; split_ifs with h
  · subst h; simp
  · rw [SimpleGraph.Walk.length_cons, seqWalk_length v hadj (i + 1) j (by omega)]; omega
termination_by j - i

private lemma seqWalk_support {V : Type*} {G : SimpleGraph V} (v : ℕ → V)
    (hadj : ∀ q, G.Adj (v q) (v (q + 1))) (i j : ℕ) (hij : i ≤ j) :
    (seqWalk v hadj i j hij).support = (List.range (j - i + 1)).map (fun k ↦ v (i + k)) := by
  rw [seqWalk]; split_ifs with h
  · subst h; simp
  · rw [SimpleGraph.Walk.support_cons, seqWalk_support v hadj (i + 1) j (by omega)]
    conv_rhs => rw [show j - i + 1 = (j - (i + 1) + 1) + 1 by omega, List.range_succ_eq_map,
      List.map_cons, Nat.add_zero, List.map_map]
    congr 1; exact List.map_congr_left fun k _ ↦ by dsimp; exact congrArg v (by omega)
termination_by j - i

private lemma seqWalk_edges {V : Type*} {G : SimpleGraph V} (v : ℕ → V)
    (hadj : ∀ q, G.Adj (v q) (v (q + 1))) (i j : ℕ) (hij : i ≤ j) :
    (seqWalk v hadj i j hij).edges =
      (List.range (j - i)).map (fun k ↦ s(v (i + k), v (i + k + 1))) := by
  rw [seqWalk]; split_ifs with h
  · subst h; simp
  · rw [SimpleGraph.Walk.edges_cons, seqWalk_edges v hadj (i + 1) j (by omega),
      show j - i = (j - (i + 1)) + 1 by omega, List.range_succ_eq_map, List.map_cons,
      Nat.add_zero, List.map_map]
    congr 1; exact List.map_congr_left fun k _ ↦ by
      dsimp; exact congrArg₂ (fun x y ↦ s(v x, v y)) (by omega) (by omega)
termination_by j - i

private lemma copy_cons_rfl {V : Type*} {G : SimpleGraph V} {u v₁ w₁ w₂ : V}
    (h : G.Adj u v₁) (p : G.Walk v₁ w₁) (hw : w₁ = w₂) :
    (SimpleGraph.Walk.cons h p).copy rfl hw = .cons h (p.copy rfl hw) := by subst hw; rfl

private lemma isCycle_seqWalk_of_inj {V : Type*} {G : SimpleGraph V} (v : ℕ → V)
    (hadj : ∀ q, G.Adj (v q) (v (q + 1))) (i₀ i₁ : ℕ) (hd3 : 3 ≤ i₁ - i₀) (hij : i₀ ≤ i₁)
    {u : V} (h0 : v i₀ = u) (hd : v i₁ = u)
    (hinj : ∀ ⦃a b : ℕ⦄, a < i₁ - i₀ → b < i₁ - i₀ → v (i₀ + a) = v (i₀ + b) → a = b) :
    ((seqWalk v hadj i₀ i₁ hij).copy h0 hd).IsCycle := by
  subst h0; rw [seqWalk]
  split_ifs with h0eq
  · omega
  · rw [copy_cons_rfl]
    set m₁ := i₁ - i₀ - 1
    have hm₁ : i₁ - (i₀ + 1) = m₁ := by omega
    have hm₂ : i₁ - i₀ = m₁ + 1 := by omega
    let p := (seqWalk v hadj (i₀ + 1) i₁ (by omega)).copy rfl hd
    have hp_path : p.IsPath := by
      refine SimpleGraph.Walk.IsPath.mk' ?_
      rw [SimpleGraph.Walk.support_copy, seqWalk_support, hm₁,
        List.nodup_map_iff_inj_on List.nodup_range]
      intro a ha b hb hab; rw [List.mem_range] at ha hb
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ ha) with rfl | ha' <;>
        rcases eq_or_lt_of_le (Nat.le_of_lt_succ hb) with rfl | hb'
      · rfl
      · rw [show i₀ + 1 + m₁ = i₁ by omega, hd] at hab
        have h0b := hinj (a := 0) (b := b + 1) (by omega) (by omega)
          (by simpa [Nat.add_assoc, Nat.add_comm 1 b] using hab)
        omega
      · rw [show i₀ + 1 + m₁ = i₁ by omega, hd] at hab
        have h0a := hinj (a := 0) (b := a + 1) (by omega) (by omega)
          (by simpa [Nat.add_assoc, Nat.add_comm 1 a] using hab.symm)
        omega
      · have hab' := hinj (a := a + 1) (b := b + 1) (by omega) (by omega)
          (by simpa [Nat.add_assoc, Nat.add_comm 1] using hab)
        omega
    have hp_not_mem : s(v i₀, v (i₀ + 1)) ∉ p.edges := by
      rw [SimpleGraph.Walk.edges_copy, seqWalk_edges, hm₁]
      simp only [List.mem_map, List.mem_range, not_exists, not_and]
      intro k hk hedge; rw [Sym2.eq_iff] at hedge; rcases hedge with ⟨h1, _⟩ | ⟨h1, h2⟩
      · have h0k := hinj (a := 0) (b := k + 1) (by omega) (by omega)
          (by simpa [Nat.add_assoc, Nat.add_comm 1 k] using h1.symm)
        omega
      · obtain rfl : k = 0 := by
          have hk1 := hinj (a := 1) (b := k + 1) (by omega) (by omega)
            (by simpa [Nat.add_assoc, Nat.add_comm 1 k] using h1.symm)
          omega
        have h02 := hinj (a := 0) (b := 2) (by omega) (by omega)
          (by simpa [Nat.add_assoc] using h2.symm)
        omega
    exact (SimpleGraph.Walk.cons_isCycle_iff p (hadj i₀)).mpr ⟨hp_path, hp_not_mem⟩

private lemma exists_isCycle_le_of_eq_add {V : Type*} {G : SimpleGraph V} (v : ℕ → V)
    (hadj : ∀ q, G.Adj (v q) (v (q + 1))) (hnb : ∀ q, v (q + 2) ≠ v q)
    {d₀ i : ℕ} (hd₀ : 1 ≤ d₀) (heq : v (i + d₀) = v i) :
    ∃ (u : V) (w : G.Walk u u), w.IsCycle ∧ w.length ≤ d₀ := by
  classical
  have hex : ∃ d : ℕ, 1 ≤ d ∧ ∃ j : ℕ, v (j + d) = v j := ⟨d₀, hd₀, i, heq⟩
  obtain ⟨hd1, i₀, hi₀⟩ := Nat.find_spec hex
  set d := Nat.find hex
  have hd_le : d ≤ d₀ := Nat.find_min' hex ⟨hd₀, i, heq⟩
  have h1 : d ≠ 1 := fun h ↦ (hadj i₀).ne (by rw [h] at hi₀; exact hi₀.symm)
  have h2 : d ≠ 2 := fun h ↦ hnb i₀ (by rwa [h] at hi₀)
  have hinj : ∀ ⦃a b : ℕ⦄, a < i₀ + d - i₀ → b < i₀ + d - i₀ → v (i₀ + a) = v (i₀ + b) → a = b := by
    intro a b ha hb hab; rcases lt_trichotomy a b with hlt | rfl | hgt
    · exact False.elim (Nat.find_min hex (m := b - a) (by omega)
        ⟨by omega, i₀ + a, by rw [show i₀ + a + (b - a) = i₀ + b by omega, hab.symm]⟩)
    · rfl
    · exact False.elim (Nat.find_min hex (m := a - b) (by omega)
        ⟨by omega, i₀ + b, by rw [show i₀ + b + (a - b) = i₀ + a by omega, hab]⟩)
  refine ⟨v i₀, (seqWalk v hadj i₀ (i₀ + d) (by omega)).copy rfl hi₀,
    isCycle_seqWalk_of_inj v hadj i₀ (i₀ + d) (by omega) (by omega) rfl hi₀ hinj, ?_⟩
  rw [SimpleGraph.Walk.length_copy, seqWalk_length]; omega
end TannerWalkHelpers

/-- Explicit $4m$-periodic Tanner vertex sequence of $\underline{u}(k)$ in $\hat{H}_Z$ generated by
the support of $\underline{h}_{k,r}$ (`main.tex:1289–1318`). -/
def utcbcTannerSeqZ {m P : ℕ} (f g : ZMod m → Equiv.Perm (ZMod P)) (k : ZMod m) (r : ZMod P)
    (q : ℕ) : (Fin 2 × ZMod P) ⊕ ((ZMod m ⊕ ZMod m) × ZMod P) :=
  let s : ZMod m := ((q / 4 : ℕ) : ZMod m)
  match q % 4 with
  | 0 => Sum.inr (Sum.inl s, utcbcColL f k r s)
  | 1 => Sum.inl (0, utcbcRowL f g k r 0 s)
  | 2 => Sum.inr (Sum.inr (k - s), utcbcColR g k r (k - s))
  | _ => Sum.inl (1, utcbcRowL f g k r 1 (s + 1))

private lemma utcbcTannerSeqZ_adj {m P : ℕ} (f g : ZMod m → Equiv.Perm (ZMod P))
    (k : ZMod m) (r : ZMod P)
    (hcomm : ∀ ℓ : ZMod m, Commute (f ℓ) (g (-k - ℓ)) ∧ Commute (f ℓ) (g (1 - k - ℓ))) (q : ℕ) :
    (tannerGraph (expandPermArray (protographPermArrayZ 2 f g))).Adj
      (utcbcTannerSeqZ f g k r q) (utcbcTannerSeqZ f g k r (q + 1)) := by
  rcases (by omega : q % 4 = 0 ∨ q % 4 = 1 ∨ q % 4 = 2 ∨ q % 4 = 3) with hq | hq | hq | hq
  · simp only [utcbcTannerSeqZ, hq, show (q + 1) % 4 = 1 by omega,
      show (q + 1) / 4 = q / 4 by omega, tannerGraph_expandPermArray_adj_inr_inl,
      protographPermArrayZ_inl, Fin.val_zero, Nat.cast_zero, sub_zero, utcbcRowL_apply,
      utcbcColL_apply]
  · simp only [utcbcTannerSeqZ, hq, show (q + 1) % 4 = 2 by omega,
      show (q + 1) / 4 = q / 4 by omega, tannerGraph_expandPermArray_adj_inl_inr,
      protographPermArrayZ_inr, Fin.val_zero, Nat.cast_zero, sub_zero, utcbcRowL_apply,
      utcbcColR_apply]
    set s : ZMod m := ((q / 4 : ℕ) : ZMod m)
    have hc := (commute_inv_triple (hcomm (s - k)).1).1
    rw [show -k - (s - k) = -s by ring] at hc
    rw [show -(k - s) = s - k by ring, show k - s - k = -s by ring]
    exact congr_fun (congr_arg DFunLike.coe hc.eq) r
  · simp only [utcbcTannerSeqZ, hq, show (q + 1) % 4 = 3 by omega,
      show (q + 1) / 4 = q / 4 by omega, tannerGraph_expandPermArray_adj_inr_inl,
      protographPermArrayZ_inr, Fin.val_one, Nat.cast_one, utcbcRowL_apply, utcbcColR_apply]
    set s : ZMod m := ((q / 4 : ℕ) : ZMod m)
    have hc := (commute_inv_triple (hcomm (s + 1 - k)).2).1
    rw [show 1 - k - (s + 1 - k) = -s by ring] at hc
    rw [show -(k - s - 1) = s + 1 - k by ring, show k - s - k = -s by ring,
      show -(s + 1 - 1) = -s by ring]
    exact congr_fun (congr_arg DFunLike.coe hc.eq) r
  · simp only [utcbcTannerSeqZ, hq, show (q + 1) % 4 = 0 by omega,
      show (q + 1) / 4 = q / 4 + 1 by omega, Nat.cast_add, Nat.cast_one,
      tannerGraph_expandPermArray_adj_inl_inr, protographPermArrayZ_inl, Fin.val_one,
      add_sub_cancel_right, utcbcRowL_apply, utcbcColL_apply]

private lemma utcbcTannerSeqZ_nonbacktracking {m P : ℕ} (f g : ZMod m → Equiv.Perm (ZMod P))
    (k : ZMod m) (r : ZMod P) (q : ℕ) :
    utcbcTannerSeqZ f g k r (q + 2) ≠ utcbcTannerSeqZ f g k r q := by
  rcases (by omega : q % 4 = 0 ∨ q % 4 = 1 ∨ q % 4 = 2 ∨ q % 4 = 3) with hq | hq | hq | hq <;>
    simp [utcbcTannerSeqZ, hq, show (q + 2) % 4 = (q % 4 + 2) % 4 by omega]

/-- **Girth $\ge 2L$ Implies Distinct UTCBC Check Rows (`main.tex:1199–1202, 1271`)**: if
$2 \le m$, the UTCBC commutativity pairs for $k$ commute, and $\hat{H}_Z$ has extended Tanner girth
at least $4m$, then `HasDistinctUTCBCRows f g k` holds. -/
theorem hasDistinctUTCBCRows_of_egirth_ge {m P : ℕ} (hm : 2 ≤ m)
    (f g : ZMod m → Equiv.Perm (ZMod P)) (k : ZMod m)
    (hcomm : ∀ ℓ : ZMod m, Commute (f ℓ) (g (-k - ℓ)) ∧ Commute (f ℓ) (g (1 - k - ℓ)))
    (hgirth : (4 * m : ℕ∞) ≤ (tannerGraph (expandPermArray (protographPermArrayZ 2 f g))).egirth) :
    HasDistinctUTCBCRows f g k := by
  have : NeZero m := ⟨by omega⟩
  rw [hasDistinctUTCBCRows_iff]; intro j r ℓ₁ ℓ₂ heq; by_contra hne
  have hcoll : ∃ q₁ q₂ : ℕ, q₁ < q₂ ∧ q₂ < 4 * m ∧
      utcbcTannerSeqZ f g k r q₂ = utcbcTannerSeqZ f g k r q₁ := by
    suffices ∃ q₁ q₂ : ℕ, q₁ ≠ q₂ ∧ q₁ < 4 * m ∧ q₂ < 4 * m ∧
        utcbcTannerSeqZ f g k r q₁ = utcbcTannerSeqZ f g k r q₂ by
      obtain ⟨q₁, q₂, hqne, hq₁, hq₂, hveq⟩ := this
      rcases lt_or_gt_of_ne hqne with hlt | hgt
      · exact ⟨q₁, q₂, hlt, hq₂, hveq.symm⟩
      · exact ⟨q₂, q₁, hgt, hq₁, hveq⟩
    fin_cases j
    · have h₁ := ℓ₁.val_lt; have h₂ := ℓ₂.val_lt
      have heq0 : utcbcRowL f g k r 0 ℓ₁ = utcbcRowL f g k r 0 ℓ₂ := heq
      refine ⟨4 * ℓ₁.val + 1, 4 * ℓ₂.val + 1,
        fun hq ↦ hne (ZMod.val_injective m (by omega)), by omega, by omega, ?_⟩
      simp only [utcbcTannerSeqZ, show (4 * ℓ₁.val + 1) % 4 = 1 by omega,
        show (4 * ℓ₂.val + 1) % 4 = 1 by omega, show (4 * ℓ₁.val + 1) / 4 = ℓ₁.val by omega,
        show (4 * ℓ₂.val + 1) / 4 = ℓ₂.val by omega, ZMod.natCast_zmod_val, heq0]
    · set s₁ := (ℓ₁ - 1).val; set s₂ := (ℓ₂ - 1).val
      have hs₁ : s₁ < m := (ℓ₁ - 1).val_lt; have hs₂ : s₂ < m := (ℓ₂ - 1).val_lt
      have heq1 : utcbcRowL f g k r 1 ℓ₁ = utcbcRowL f g k r 1 ℓ₂ := heq
      refine ⟨4 * s₁ + 3, 4 * s₂ + 3, fun hq ↦ hne ?_, by omega, by omega, ?_⟩
      · have hsub : ℓ₁ - 1 = ℓ₂ - 1 := ZMod.val_injective m (by omega)
        linear_combination hsub
      · simp only [utcbcTannerSeqZ, show (4 * s₁ + 3) % 4 = 3 by omega,
          show (4 * s₂ + 3) % 4 = 3 by omega, show (4 * s₁ + 3) / 4 = s₁ by omega,
          show (4 * s₂ + 3) / 4 = s₂ by omega, s₁, s₂, ZMod.natCast_zmod_val, sub_add_cancel, heq1]
  obtain ⟨q₁, q₂, hlt, hq₂, hveq⟩ := hcoll
  obtain ⟨u, w, hw, hlen⟩ := exists_isCycle_le_of_eq_add (utcbcTannerSeqZ f g k r)
    (utcbcTannerSeqZ_adj f g k r hcomm) (utcbcTannerSeqZ_nonbacktracking f g k r)
    (d₀ := q₂ - q₁) (i := q₁) (by omega) (by rwa [show q₁ + (q₂ - q₁) = q₂ by omega])
  exact not_lt_of_ge (hgirth.trans hw.egirth_le_length)
    (by exact_mod_cast (by omega : w.length < 4 * m))

private lemma dual_comm_of_utcbcX {m P : ℕ} (f g : ZMod m → Equiv.Perm (ZMod P)) (k : ZMod m)
    (hcomm : ∀ ℓ : ZMod m, Commute (f ℓ) (g (k - ℓ)) ∧ Commute (f ℓ) (g (k - 1 - ℓ)))
    (ℓ : ZMod m) :
    Commute (dualPermSeq g ℓ) (dualPermSeq f (-k - ℓ)) ∧
      Commute (dualPermSeq g ℓ) (dualPermSeq f (1 - k - ℓ)) := by
  simp only [dualPermSeq_at, neg_sub]
  have h₁ := (commute_inv_triple (hcomm (ℓ + k)).1).1.symm
  have h₂ := (commute_inv_triple (hcomm (ℓ + k - 1)).2).1.symm
  exact ⟨by rw [show ℓ - -k = ℓ + k by ring]; rwa [show k - (ℓ + k) = -ℓ by ring] at h₁,
    by rw [show ℓ - (1 - k) = ℓ + k - 1 by ring]; rwa [show k - 1 - (ℓ + k - 1) = -ℓ by ring] at h₂⟩

/-- Dual girth implication for $\hat{H}_X$. -/
theorem hasDistinctUTCBCRowsZ_of_egirth_ge {m P : ℕ} (hm : 2 ≤ m)
    (f g : ZMod m → Equiv.Perm (ZMod P)) (k : ZMod m)
    (hcomm : ∀ ℓ : ZMod m, Commute (f ℓ) (g (k - ℓ)) ∧ Commute (f ℓ) (g (k - 1 - ℓ)))
    (hgirth : (4 * m : ℕ∞) ≤ (tannerGraph (expandPermArray (protographPermArrayX 2 f g))).egirth) :
    HasDistinctUTCBCRowsZ f g k := by
  have hd : protographPermArrayX 2 f g = protographPermArrayZ 2 (dualPermSeq g) (dualPermSeq f) :=
    by rw [protographPermArrayZ_eq_protographPermArrayX_dualPermSeq,
         dualPermSeq_dualPermSeq, dualPermSeq_dualPermSeq]
  rw [hd] at hgirth
  exact (hasDistinctUTCBCRowsZ_iff f g k).mpr
    (hasDistinctUTCBCRows_of_egirth_ge hm (dualPermSeq g) (dualPermSeq f) k
      (dual_comm_of_utcbcX f g k hcomm) hgirth)

/-! ### 2. Theorem 4 ($L \times L$ Cycle Submatrix) and Example `\label{023404_18May25}` -/

section Theorem4
variable {m P : ℕ}

/-- Embedding of the $2m$ active variable columns of $\underline{h}_{k,r}$
(`\eqref{155227_19May25}`, `\eqref{233431_18May25}`). -/
def utcbcColEmbedX (f g : ZMod m → Equiv.Perm (ZMod P)) (k : ZMod m) (r : ZMod P) :
    ZMod m ⊕ ZMod m ↪ (ZMod m ⊕ ZMod m) × ZMod P where
  toFun | Sum.inl ℓ => (Sum.inl ℓ, utcbcColL f k r ℓ) | Sum.inr ℓ => (Sum.inr ℓ, utcbcColR g k r ℓ)
  inj'
    | Sum.inl _, Sum.inl _, h => congrArg Sum.inl (Sum.inl.inj (Prod.mk.inj h).1)
    | Sum.inl _, Sum.inr _, h | Sum.inr _, Sum.inl _, h => nomatch (Prod.mk.inj h).1
    | Sum.inr _, Sum.inr _, h => congrArg Sum.inr (Sum.inr.inj (Prod.mk.inj h).1)
@[simp, grind =] theorem utcbcColEmbedX_inl (f g : ZMod m → Equiv.Perm (ZMod P))
    (k : ZMod m) (r : ZMod P) (ℓ : ZMod m) :
    utcbcColEmbedX f g k r (Sum.inl ℓ) = (Sum.inl ℓ, utcbcColL f k r ℓ) := by rfl
@[simp, grind =] theorem utcbcColEmbedX_inr (f g : ZMod m → Equiv.Perm (ZMod P))
    (k : ZMod m) (r : ZMod P) (ℓ : ZMod m) :
    utcbcColEmbedX f g k r (Sum.inr ℓ) = (Sum.inr ℓ, utcbcColR g k r ℓ) := by rfl

/-- Embedding `Fin 2 × ZMod m ↪ Fin 2 × ZMod P` of the $2m$ active check rows of $\hat{H}_Z$ under
`HasDistinctUTCBCRows f g k`. -/
def utcbcRowEmbedZ (f g : ZMod m → Equiv.Perm (ZMod P)) (k : ZMod m) (r : ZMod P)
    (hdist : HasDistinctUTCBCRows f g k) : Fin 2 × ZMod m ↪ Fin 2 × ZMod P where
  toFun p := (p.1, utcbcRowL f g k r p.1 p.2)
  inj'
    | ⟨j₁, _⟩, ⟨_, _⟩, h => by
      obtain ⟨rfl, hr⟩ := Prod.mk.inj h; exact Prod.ext rfl (hdist.utcbcRowL_injective j₁ r hr)
@[simp, grind =] theorem utcbcRowEmbedZ_apply (f g : ZMod m → Equiv.Perm (ZMod P))
    (k : ZMod m) (r : ZMod P) (hdist : HasDistinctUTCBCRows f g k) (p : Fin 2 × ZMod m) :
    utcbcRowEmbedZ f g k r hdist p = (p.1, utcbcRowL f g k r p.1 p.2) := by rfl

/-- Sum-indexed row embedding `ZMod m ⊕ ZMod m ↪ Fin 2 × ZMod P` (`Sum.inl ℓ` for block-row `0`,
`Sum.inr ℓ` for block-row `1`) matching the $2 \times 2$ block decomposition of
`\eqref{181207_19May25}`. -/
def utcbcRowSumEmbedZ (f g : ZMod m → Equiv.Perm (ZMod P)) (k : ZMod m) (r : ZMod P)
    (hdist : HasDistinctUTCBCRows f g k) : ZMod m ⊕ ZMod m ↪ Fin 2 × ZMod P where
  toFun
    | Sum.inl ℓ => (0, utcbcRowL f g k r 0 ℓ)
    | Sum.inr ℓ => (1, utcbcRowL f g k r 1 ℓ)
  inj'
    | Sum.inl _, Sum.inl _, h => congrArg Sum.inl (hdist.utcbcRowL_injective 0 r (Prod.mk.inj h).2)
    | Sum.inl _, Sum.inr _, h | Sum.inr _, Sum.inl _, h => absurd (Prod.mk.inj h).1 (by decide)
    | Sum.inr _, Sum.inr _, h => congrArg Sum.inr (hdist.utcbcRowL_injective 1 r (Prod.mk.inj h).2)
@[simp, grind =] theorem utcbcRowSumEmbedZ_inl (f g : ZMod m → Equiv.Perm (ZMod P))
    (k : ZMod m) (r : ZMod P) (hdist : HasDistinctUTCBCRows f g k) (ℓ : ZMod m) :
    utcbcRowSumEmbedZ f g k r hdist (Sum.inl ℓ) = (0, utcbcRowL f g k r 0 ℓ) := by rfl
@[simp, grind =] theorem utcbcRowSumEmbedZ_inr (f g : ZMod m → Equiv.Perm (ZMod P))
    (k : ZMod m) (r : ZMod P) (hdist : HasDistinctUTCBCRows f g k) (ℓ : ZMod m) :
    utcbcRowSumEmbedZ f g k r hdist (Sum.inr ℓ) = (1, utcbcRowL f g k r 1 ℓ) := by rfl

/-- Exact variable support of $\underline{h}_{k,r}$ (`main.tex:1229–1236`). -/
theorem support_protographRowVecX (f g : ZMod m → Equiv.Perm (ZMod P)) (k : ZMod m) (r : ZMod P) :
    {q | protographRowVecX f g k r q ≠ 0} = Set.range (utcbcColEmbedX f g k r) := by
  ext ⟨c, x⟩
  simp only [Set.mem_ofPred, Set.mem_range, protographRowVecX_apply, ne_eq, ite_eq_right_iff,
    one_ne_zero, imp_false, Classical.not_not]
  rcases c with ℓ | ℓ
  · simp only [protographRowX_inl]
    refine ⟨fun hx ↦ ⟨Sum.inl ℓ, by simp [utcbcColL_apply, Equiv.Perm.inv_def, ← hx]⟩, ?_⟩
    rintro ⟨ℓ' | ℓ', h⟩
    · simp only [utcbcColEmbedX_inl, Prod.mk.injEq, Sum.inl.injEq] at h
      rcases h with ⟨rfl, rfl⟩; simp [utcbcColL_apply]
    · exact nomatch (Prod.mk.inj h).1
  · simp only [protographRowX_inr]
    refine ⟨fun hx ↦ ⟨Sum.inr ℓ, by simp [utcbcColR_apply, Equiv.Perm.inv_def, ← hx]⟩, ?_⟩
    rintro ⟨ℓ' | ℓ', h⟩
    · exact nomatch (Prod.mk.inj h).1
    · simp only [utcbcColEmbedX_inr, Prod.mk.injEq, Sum.inr.injEq] at h
      rcases h with ⟨rfl, rfl⟩; simp [utcbcColR_apply]

/-- For `[NeZero m]`, $\underline{h}_{k,r}$ has Hamming weight $2m = L$. -/
theorem ncard_support_protographRowVecX [NeZero m] (f g : ZMod m → Equiv.Perm (ZMod P))
    (k : ZMod m) (r : ZMod P) :
    Set.ncard {q | protographRowVecX f g k r q ≠ 0} = 2 * m := by
  rw [support_protographRowVecX, Set.ncard_range_of_injective (utcbcColEmbedX f g k r).injective,
    Nat.card_sum, Nat.card_zmod, two_mul]

/-- Active check rows of $\hat{H}_Z$ overlapping $\underline{h}_{k,r}$ (`main.tex:1237–1268`). -/
theorem activeCheckRows_protographPermArrayZ (f g : ZMod m → Equiv.Perm (ZMod P))
    (k : ZMod m) (r : ZMod P)
    (hcomm : ∀ (j : Fin 2) (ℓ : ZMod m), Commute (f (ℓ - k)) (g ((j.val : ZMod m) - ℓ))) :
    {p : Fin 2 × ZMod P | ∃ q, protographRowVecX f g k r q ≠ 0 ∧
      expandPermArray (protographPermArrayZ 2 f g) p q ≠ 0} =
      Set.range fun p : Fin 2 × ZMod m ↦ (p.1, utcbcRowL f g k r p.1 p.2) := by
  ext ⟨j, y⟩
  have hsup := Set.ext_iff.mp (support_protographRowVecX f g k r)
  simp only [Set.mem_ofPred] at hsup
  simp only [Set.mem_ofPred, hsup, Set.mem_range]; constructor
  · rintro ⟨q, ⟨ℓ | ℓ', rfl⟩, hy⟩
    · rw [utcbcColEmbedX_inl, expandPermArray_ne_zero_iff] at hy
      exact ⟨(j, ℓ), Prod.ext rfl (by simpa [protographPermArrayZ_inl, utcbcRowL_apply] using hy)⟩
    · rw [utcbcColEmbedX_inr, expandPermArray_ne_zero_iff, protographPermArrayZ_inr,
        utcbcColR_apply] at hy
      refine ⟨(j, (j.val : ZMod m) + k - ℓ'), Prod.ext rfl ?_⟩
      rw [utcbcRowL_eq_utcbcRowR f g k r j _ (hcomm j _),
        show (j.val : ZMod m) + k - ((j.val : ZMod m) + k - ℓ') = ℓ' by ring, utcbcRowR_apply, hy]
  · rintro ⟨⟨j', ℓ⟩, h⟩; obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact ⟨_, ⟨Sum.inl ℓ, rfl⟩, by simp [protographPermArrayZ_inl, utcbcRowL_apply]⟩

/-- Under `HasDistinctUTCBCRows f g k`, $\hat{H}_Z$ has $2m = L$ active check rows on
$\underline{h}_{k,r}$. -/
theorem ncard_activeCheckRows_protographPermArrayZ (f g : ZMod m → Equiv.Perm (ZMod P))
    (k : ZMod m) (r : ZMod P)
    (hcomm : ∀ (j : Fin 2) (ℓ : ZMod m), Commute (f (ℓ - k)) (g ((j.val : ZMod m) - ℓ)))
    (hdist : HasDistinctUTCBCRows f g k) :
    Set.ncard {p : Fin 2 × ZMod P | ∃ q, protographRowVecX f g k r q ≠ 0 ∧
      expandPermArray (protographPermArrayZ 2 f g) p q ≠ 0} = 2 * m := by
  rw [activeCheckRows_protographPermArrayZ f g k r hcomm]
  have hrange : (Set.range fun p : Fin 2 × ZMod m ↦ (p.1, utcbcRowL f g k r p.1 p.2)) =
      Set.range (utcbcRowEmbedZ f g k r hdist) := by ext; simp
  rw [hrange, Set.ncard_range_of_injective (utcbcRowEmbedZ f g k r hdist).injective,
    Nat.card_prod, Nat.card_fin, Nat.card_zmod]

/-- Anti-diagonal $m \times m$ binary permutation matrix $M^{(k)}$ (`\eqref{181207_19May25}`,
`main.tex:1218–1226`) with $(M^{(k)})_{i,j} = 1 \iff i + j = k$. -/
def antiDiagPermMatrix (k : ZMod m) : Matrix (ZMod m) (ZMod m) (ZMod 2) :=
  Matrix.of fun i j ↦ if i + j = k then 1 else 0
@[simp, grind =] theorem antiDiagPermMatrix_apply (k i j : ZMod m) :
    antiDiagPermMatrix k i j = if i + j = k then 1 else 0 := by rfl

/-- **Theorem 4 (`\label{053905_28Apr25}`, `\eqref{181207_19May25}`)**: under commutativity and
`HasDistinctUTCBCRows f g k`, the $2m \times 2m$ submatrix of $\hat{H}_Z$ on the active check rows
and variable support of $\underline{h}_{k,r}$ equals
$\begin{bmatrix} I_m & M^{(k)} \\ I_m & M^{(k+1)} \end{bmatrix}$. -/
theorem submatrix_protographPermArrayZ_utcbc
    (f g : ZMod m → Equiv.Perm (ZMod P)) (k : ZMod m) (r : ZMod P)
    (hcomm : ∀ (j : Fin 2) (ℓ : ZMod m), Commute (f (ℓ - k)) (g ((j.val : ZMod m) - ℓ)))
    (hdist : HasDistinctUTCBCRows f g k) :
    (expandPermArray (protographPermArrayZ 2 f g)).submatrix
        (utcbcRowSumEmbedZ f g k r hdist) (utcbcColEmbedX f g k r) =
      Matrix.fromBlocks (1 : Matrix (ZMod m) (ZMod m) (ZMod 2)) (antiDiagPermMatrix k)
        (1 : Matrix (ZMod m) (ZMod m) (ZMod 2)) (antiDiagPermMatrix (k + 1)) := by
  ext (i | i) (j | j)
  · simp only [submatrix_apply, utcbcRowSumEmbedZ_inl, utcbcColEmbedX_inl, expandPermArray_apply,
      protographPermArrayZ_inl, fromBlocks_apply₁₁, Matrix.one_apply]
    have hL : (g (-(j - (0 : Fin 2).val)))⁻¹ (utcbcColL f k r j) = utcbcRowL f g k r 0 j := by
      simp [utcbcRowL_apply, utcbcColL_apply]
    simp only [hL, (hdist.utcbcRowL_injective 0 r).eq_iff, eq_comm]
  · simp only [submatrix_apply, utcbcRowSumEmbedZ_inl, utcbcColEmbedX_inr, expandPermArray_apply,
      protographPermArrayZ_inr, Fin.val_zero, Nat.cast_zero, sub_zero, fromBlocks_apply₁₂,
      antiDiagPermMatrix_apply]
    have hR : (f (-j))⁻¹ (utcbcColR g k r j) = utcbcRowL f g k r 0 (k - j) := by
      rw [utcbcRowL_eq_utcbcRowR f g k r 0 (k - j) (hcomm 0 (k - j))]
      simp [utcbcRowR_apply, utcbcColR_apply]
    have hiff : (k - j = i) ↔ (i + j = k) :=
      ⟨fun h ↦ by linear_combination -h, fun h ↦ by linear_combination -h⟩
    simp only [hR, (hdist.utcbcRowL_injective 0 r).eq_iff, hiff]
  · simp only [submatrix_apply, utcbcRowSumEmbedZ_inr, utcbcColEmbedX_inl, expandPermArray_apply,
      protographPermArrayZ_inl, fromBlocks_apply₂₁, Matrix.one_apply]
    have hL : (g (-(j - (1 : Fin 2).val)))⁻¹ (utcbcColL f k r j) = utcbcRowL f g k r 1 j := by
      simp [utcbcRowL_apply, utcbcColL_apply]
    simp only [hL, (hdist.utcbcRowL_injective 1 r).eq_iff, eq_comm]
  · simp only [submatrix_apply, utcbcRowSumEmbedZ_inr, utcbcColEmbedX_inr, expandPermArray_apply,
      protographPermArrayZ_inr, Fin.val_one, Nat.cast_one, fromBlocks_apply₂₂,
      antiDiagPermMatrix_apply]
    have hR : (f (-(j - 1)))⁻¹ (utcbcColR g k r j) = utcbcRowL f g k r 1 (1 + k - j) := by
      rw [utcbcRowL_eq_utcbcRowR f g k r 1 (1 + k - j) (hcomm 1 (1 + k - j))]
      simp [utcbcRowR_apply, utcbcColR_apply, show (1 : ZMod m) + k - (1 + k - j) = j by ring]
    have hiff : (1 + k - j = i) ↔ (i + j = k + 1) :=
      ⟨fun h ↦ by linear_combination -h, fun h ↦ by linear_combination -h⟩
    simp only [hR, (hdist.utcbcRowL_injective 1 r).eq_iff, hiff]

/-- Every row and every column of the $2m \times 2m$ cycle submatrix `\eqref{181207_19May25}` has
Hamming weight $2$ (`main.tex:1225–1226`). -/
theorem rowWeight_and_colWeight_utcbcSubmatrix [NeZero m] (k : ZMod m) :
    let M := Matrix.fromBlocks (1 : Matrix (ZMod m) (ZMod m) (ZMod 2)) (antiDiagPermMatrix k)
      (1 : Matrix (ZMod m) (ZMod m) (ZMod 2)) (antiDiagPermMatrix (k + 1))
    (∀ u : ZMod m ⊕ ZMod m, (rowSupport M u).card = 2) ∧
      (∀ v : ZMod m ⊕ ZMod m, (colSupport M v).card = 2) := by
  classical
  intro M; refine ⟨?_, ?_⟩
  · rintro (i | i)
    · have h : rowSupport M (Sum.inl i) = {Sum.inl i, Sum.inr (k - i)} := by
        ext (j | j) <;> simp only [mem_rowSupport_iff, M, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
          Matrix.one_apply, antiDiagPermMatrix_apply, ne_eq, ite_eq_right_iff, one_ne_zero,
          imp_false, Classical.not_not, Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq,
          Sum.inr.injEq, reduceCtorEq, false_or, or_false]
        · exact eq_comm
        · exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩
      rw [h, Finset.card_pair (by simp)]
    · have h : rowSupport M (Sum.inr i) = {Sum.inl i, Sum.inr (k + 1 - i)} := by
        ext (j | j) <;> simp only [mem_rowSupport_iff, M, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
          Matrix.one_apply, antiDiagPermMatrix_apply, ne_eq, ite_eq_right_iff, one_ne_zero,
          imp_false, Classical.not_not, Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq,
          Sum.inr.injEq, reduceCtorEq, false_or, or_false]
        · exact eq_comm
        · exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩
      rw [h, Finset.card_pair (by simp)]
  · rintro (j | j)
    · have h : colSupport M (Sum.inl j) = {Sum.inl j, Sum.inr j} := by
        ext (i | i) <;> simp [mem_colSupport_iff, M, Matrix.one_apply]
      rw [h, Finset.card_pair (by simp)]
    · have h : colSupport M (Sum.inr j) = {Sum.inl (k - j), Sum.inr (k + 1 - j)} := by
        ext (i | i) <;> simp only [mem_colSupport_iff, M, fromBlocks_apply₁₂, fromBlocks_apply₂₂,
          antiDiagPermMatrix_apply, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false,
          Classical.not_not, Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq,
          Sum.inr.injEq, reduceCtorEq, false_or, or_false] <;>
          exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩
      rw [h, Finset.card_pair (by simp)]

/-- Dual Theorem 4 (`main.tex:1322–1327`): $2m \times 2m$ submatrix of $\hat{H}_X$ on the active
rows and variable support of `protographRowVecZ f g k r` under `HasDistinctUTCBCRowsZ f g k`. -/
theorem submatrix_protographPermArrayX_utcbc
    (f g : ZMod m → Equiv.Perm (ZMod P)) (k : ZMod m) (r : ZMod P)
    (hcomm : ∀ (j : Fin 2) (ℓ : ZMod m), Commute (g (k - ℓ)) (f (ℓ - (j.val : ZMod m))))
    (hdist : HasDistinctUTCBCRowsZ f g k) :
    (expandPermArray (protographPermArrayX 2 f g)).submatrix
        (utcbcRowSumEmbedZ (dualPermSeq g) (dualPermSeq f) k r
          ((hasDistinctUTCBCRowsZ_iff f g k).mp hdist))
        (utcbcColEmbedX (dualPermSeq g) (dualPermSeq f) k r) =
      Matrix.fromBlocks (1 : Matrix (ZMod m) (ZMod m) (ZMod 2)) (antiDiagPermMatrix k)
        (1 : Matrix (ZMod m) (ZMod m) (ZMod 2)) (antiDiagPermMatrix (k + 1)) := by
  have hd : protographPermArrayX 2 f g = protographPermArrayZ 2 (dualPermSeq g) (dualPermSeq f) :=
    by rw [protographPermArrayZ_eq_protographPermArrayX_dualPermSeq,
         dualPermSeq_dualPermSeq, dualPermSeq_dualPermSeq]
  rw [hd]; refine submatrix_protographPermArrayZ_utcbc (dualPermSeq g) (dualPermSeq f) k r ?_ _
  intro j ℓ; simp only [dualPermSeq_at, neg_sub]; exact (commute_inv_triple (hcomm j ℓ)).1

/-- Closed Tanner walk of length $4m = 2L$ in $\hat{H}_Z$ traversing the blocks of
`utcbcBlockCycleZ hm k` from `(Sum.inl 0, utcbcColL f k r 0)`. -/
def utcbcTannerWalkZ (f g : ZMod m → Equiv.Perm (ZMod P)) (k : ZMod m) (r : ZMod P)
    (hcomm : ∀ ℓ : ZMod m, Commute (f ℓ) (g (-k - ℓ)) ∧ Commute (f ℓ) (g (1 - k - ℓ))) :
    (tannerGraph (expandPermArray (protographPermArrayZ 2 f g))).Walk
      (Sum.inr (Sum.inl 0, utcbcColL f k r 0)) (Sum.inr (Sum.inl 0, utcbcColL f k r 0)) :=
  (seqWalk (utcbcTannerSeqZ f g k r) (utcbcTannerSeqZ_adj f g k r hcomm) 0 (4 * m)
    (Nat.zero_le _)).copy (by simp [utcbcTannerSeqZ])
    (by simp [utcbcTannerSeqZ, show (4 * m) % 4 = 0 by omega, show (4 * m) / 4 = m by omega])
@[simp] theorem utcbcTannerWalkZ_length (f g : ZMod m → Equiv.Perm (ZMod P))
    (k : ZMod m) (r : ZMod P)
    (hcomm : ∀ ℓ : ZMod m, Commute (f ℓ) (g (-k - ℓ)) ∧ Commute (f ℓ) (g (1 - k - ℓ))) :
    (utcbcTannerWalkZ f g k r hcomm).length = 4 * m := by
  rw [utcbcTannerWalkZ, SimpleGraph.Walk.length_copy, seqWalk_length, Nat.sub_zero]

private lemma utcbcTannerSeqZ_inj (hm : 2 ≤ m) (f g : ZMod m → Equiv.Perm (ZMod P))
    (k : ZMod m) (r : ZMod P) (hdist : HasDistinctUTCBCRows f g k)
    {a b : ℕ} (ha : a < 4 * m) (hb : b < 4 * m)
    (hab : utcbcTannerSeqZ f g k r a = utcbcTannerSeqZ f g k r b) : a = b := by
  have : NeZero m := ⟨by omega⟩
  have hcast : ∀ u v : ℕ, u < m → v < m → (u : ZMod m) = (v : ZMod m) → u = v :=
    fun u v hu hv h ↦ by
      have hv_eq := congrArg ZMod.val h
      simpa [ZMod.val_natCast_of_lt hu, ZMod.val_natCast_of_lt hv] using hv_eq
  rcases (by omega : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3) with ha4 | ha4 | ha4 | ha4 <;>
    rcases (by omega : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3) with hb4 | hb4 | hb4 | hb4 <;>
    simp only [utcbcTannerSeqZ, ha4, hb4] at hab <;> try cases hab
  · have hdiv := hcast (a / 4) (b / 4) (by omega) (by omega)
      (Sum.inl.inj (Prod.mk.inj (Sum.inr.inj hab)).1); omega
  · have hdiv := hcast (a / 4) (b / 4) (by omega) (by omega)
      (hdist.utcbcRowL_injective 0 r (Prod.mk.inj (Sum.inl.inj hab)).2); omega
  · have heq := Sum.inr.inj (Prod.mk.inj (Sum.inr.inj hab)).1
    have hdiv := hcast (a / 4) (b / 4) (by omega) (by omega) (by linear_combination -heq); omega
  · have heq := hdist.utcbcRowL_injective 1 r (Prod.mk.inj (Sum.inl.inj hab)).2
    have hdiv := hcast (a / 4) (b / 4) (by omega) (by omega) (by linear_combination heq); omega

/-- **Theorem 4 Tanner Cycle (`main.tex:1289–1321`)**: under $2 \le m$, UTCBC commutativity, and
`HasDistinctUTCBCRows f g k`, `utcbcTannerWalkZ` is a simple Tanner cycle of length $4m$ following
`utcbcBlockCycleZ hm k` whose variable-node and check-node sets are the exact column support and
active check rows of $\underline{h}_{k,r}$. -/
theorem utcbcTannerWalkZ_isCycle_and_support (hm : 2 ≤ m)
    (f g : ZMod m → Equiv.Perm (ZMod P)) (k : ZMod m) (r : ZMod P)
    (hcomm : ∀ ℓ : ZMod m, Commute (f ℓ) (g (-k - ℓ)) ∧ Commute (f ℓ) (g (1 - k - ℓ)))
    (hdist : HasDistinctUTCBCRows f g k) :
    (utcbcTannerWalkZ f g k r hcomm).IsCycle ∧
      (∀ t : Fin (2 * m),
        (∃ x, utcbcTannerSeqZ f g k r (2 * t.val) =
          Sum.inr ((utcbcBlockCycleZ hm k).colIdx t, x)) ∧
        (∃ y, utcbcTannerSeqZ f g k r (2 * t.val + 1) =
          Sum.inl ((utcbcBlockCycleZ hm k).rowIdx t, y))) ∧
      {q | Sum.inr q ∈ (utcbcTannerWalkZ f g k r hcomm).support} =
        Set.range (utcbcColEmbedX f g k r) ∧
      {p | Sum.inl p ∈ (utcbcTannerWalkZ f g k r hcomm).support} =
        Set.range (utcbcRowEmbedZ f g k r hdist) := by
  have : NeZero m := ⟨by omega⟩
  have hcyc : (utcbcTannerWalkZ f g k r hcomm).IsCycle := by
    rw [utcbcTannerWalkZ]
    exact isCycle_seqWalk_of_inj (utcbcTannerSeqZ f g k r) (utcbcTannerSeqZ_adj f g k r hcomm)
      0 (4 * m) (by omega) (Nat.zero_le _) _ _
      (fun a b ha hb h ↦ utcbcTannerSeqZ_inj hm f g k r hdist (by omega) (by omega)
        (by simpa using h))
  have hmem_sup : ∀ v, v ∈ (utcbcTannerWalkZ f g k r hcomm).support ↔
      ∃ q < 4 * m, utcbcTannerSeqZ f g k r q = v := by
    intro v; rw [utcbcTannerWalkZ, SimpleGraph.Walk.support_copy, seqWalk_support]
    simp only [Nat.sub_zero, Nat.zero_add, List.mem_map, List.mem_range]
    refine ⟨fun ⟨q, hq, hv⟩ ↦ ?_, fun ⟨q, hq, hv⟩ ↦ ⟨q, by omega, hv⟩⟩
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hq) with rfl | hlt
    · exact ⟨0, by omega, by
        simpa [utcbcTannerSeqZ, show (4 * m) % 4 = 0 by omega, show (4 * m) / 4 = m by omega]
          using hv⟩
    · exact ⟨q, hlt, hv⟩
  refine ⟨hcyc, fun t ↦ ?_, ?_, ?_⟩
  · rcases Nat.even_or_odd' t.val with ⟨s, ht | ht⟩
    · simp only [utcbcBlockCycleZ_colIdx, utcbcBlockCycleZ_rowIdx, utcbcCols_def, ht,
        show (2 * s) % 2 = 0 by omega, show (2 * s) / 2 = s by omega, ↓reduceIte, Fin.zero_eta,
        utcbcTannerSeqZ, show 2 * (2 * s) % 4 = 0 by omega, show 2 * (2 * s) / 4 = s by omega,
        show (2 * (2 * s) + 1) % 4 = 1 by omega, show (2 * (2 * s) + 1) / 4 = s by omega]
      exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
    · simp only [utcbcBlockCycleZ_colIdx, utcbcBlockCycleZ_rowIdx, utcbcCols_def, ht,
        show (2 * s + 1) % 2 = 1 by omega, show (2 * s + 1) / 2 = s by omega, one_ne_zero,
        ↓reduceIte, Fin.mk_one, utcbcTannerSeqZ, show 2 * (2 * s + 1) % 4 = 2 by omega,
        show 2 * (2 * s + 1) / 4 = s by omega, show (2 * (2 * s + 1) + 1) % 4 = 3 by omega,
        show (2 * (2 * s + 1) + 1) / 4 = s by omega]
      exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
  · ext q; simp only [Set.mem_ofPred, hmem_sup, Set.mem_range]; constructor
    · rintro ⟨n, _, hn⟩
      rcases (by omega : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3) with h4 | h4 | h4 | h4 <;>
        simp only [utcbcTannerSeqZ, h4] at hn <;> cases hn
      · exact ⟨Sum.inl _, rfl⟩
      · exact ⟨Sum.inr _, rfl⟩
    · rintro ⟨ℓ | ℓ, rfl⟩
      · exact ⟨4 * ℓ.val, by have := ℓ.val_lt; omega, by
          simp [utcbcTannerSeqZ, show (4 * ℓ.val) % 4 = 0 by omega,
            show (4 * ℓ.val) / 4 = ℓ.val by omega]⟩
      · set s := (k - ℓ).val
        exact ⟨4 * s + 2, by have := (k - ℓ).val_lt; omega, by
          simp [utcbcTannerSeqZ, show (4 * s + 2) % 4 = 2 by omega,
            show (4 * s + 2) / 4 = s by omega, s, show k - (k - ℓ) = ℓ by ring]⟩
  · ext p; simp only [Set.mem_ofPred, hmem_sup, Set.mem_range]; constructor
    · rintro ⟨n, _, hn⟩
      rcases (by omega : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3) with h4 | h4 | h4 | h4 <;>
        simp only [utcbcTannerSeqZ, h4] at hn <;> cases hn
      · exact ⟨(0, _), rfl⟩
      · exact ⟨(1, _), rfl⟩
    · rintro ⟨⟨j, ℓ⟩, rfl⟩; fin_cases j
      · exact ⟨4 * ℓ.val + 1, by have := ℓ.val_lt; omega, by
          simp [utcbcTannerSeqZ, show (4 * ℓ.val + 1) % 4 = 1 by omega,
            show (4 * ℓ.val + 1) / 4 = ℓ.val by omega]⟩
      · set s := (ℓ - 1).val
        exact ⟨4 * s + 3, by have := (ℓ - 1).val_lt; omega, by
          simp [utcbcTannerSeqZ, show (4 * s + 3) % 4 = 3 by omega,
            show (4 * s + 3) / 4 = s by omega, s]⟩

/-- Explicit $4m$-periodic Tanner vertex sequence of $\underline{u}(k)$ in $\hat{H}_X$ generated by
the support of `protographRowVecZ f g k r` (`main.tex:1326`). -/
def utcbcTannerSeqX (f g : ZMod m → Equiv.Perm (ZMod P)) (k : ZMod m) (r : ZMod P)
    (q : ℕ) : (Fin 2 × ZMod P) ⊕ ((ZMod m ⊕ ZMod m) × ZMod P) :=
  utcbcTannerSeqZ (dualPermSeq g) (dualPermSeq f) k r q

private lemma utcbcTannerSeqX_adj (f g : ZMod m → Equiv.Perm (ZMod P))
    (k : ZMod m) (r : ZMod P)
    (hcomm : ∀ ℓ : ZMod m, Commute (f ℓ) (g (k - ℓ)) ∧ Commute (f ℓ) (g (k - 1 - ℓ))) (q : ℕ) :
    (tannerGraph (expandPermArray (protographPermArrayX 2 f g))).Adj
      (utcbcTannerSeqX f g k r q) (utcbcTannerSeqX f g k r (q + 1)) := by
  have hd : protographPermArrayX 2 f g = protographPermArrayZ 2 (dualPermSeq g) (dualPermSeq f) :=
    by rw [protographPermArrayZ_eq_protographPermArrayX_dualPermSeq,
         dualPermSeq_dualPermSeq, dualPermSeq_dualPermSeq]
  rw [hd]; exact utcbcTannerSeqZ_adj (dualPermSeq g) (dualPermSeq f) k r
    (dual_comm_of_utcbcX f g k hcomm) q

/-- Closed Tanner walk of length $4m = 2L$ in $\hat{H}_X$ traversing the blocks of
`utcbcBlockCycleX hm k` (`main.tex:1326`). -/
def utcbcTannerWalkX (f g : ZMod m → Equiv.Perm (ZMod P)) (k : ZMod m) (r : ZMod P)
    (hcomm : ∀ ℓ : ZMod m, Commute (f ℓ) (g (k - ℓ)) ∧ Commute (f ℓ) (g (k - 1 - ℓ))) :
    (tannerGraph (expandPermArray (protographPermArrayX 2 f g))).Walk
      (Sum.inr (Sum.inl 0, utcbcColL (dualPermSeq g) k r 0))
      (Sum.inr (Sum.inl 0, utcbcColL (dualPermSeq g) k r 0)) :=
  (seqWalk (utcbcTannerSeqX f g k r) (utcbcTannerSeqX_adj f g k r hcomm) 0 (4 * m)
    (Nat.zero_le _)).copy (by simp [utcbcTannerSeqX, utcbcTannerSeqZ])
    (by simp [utcbcTannerSeqX, utcbcTannerSeqZ, show (4 * m) % 4 = 0 by omega,
      show (4 * m) / 4 = m by omega])

@[simp] theorem utcbcTannerWalkX_length (f g : ZMod m → Equiv.Perm (ZMod P))
    (k : ZMod m) (r : ZMod P)
    (hcomm : ∀ ℓ : ZMod m, Commute (f ℓ) (g (k - ℓ)) ∧ Commute (f ℓ) (g (k - 1 - ℓ))) :
    (utcbcTannerWalkX f g k r hcomm).length = 4 * m := by
  rw [utcbcTannerWalkX, SimpleGraph.Walk.length_copy, seqWalk_length, Nat.sub_zero]

/-- **Dual Theorem 4 Tanner Cycle (`main.tex:1326`)**: under $2 \le m$, dual UTCBC commutativity,
and `HasDistinctUTCBCRowsZ f g k`, `utcbcTannerWalkX` is a simple Tanner cycle of length $4m$ in
$\hat{H}_X$ following `utcbcBlockCycleX hm k`. -/
theorem utcbcTannerWalkX_isCycle_and_support (hm : 2 ≤ m)
    (f g : ZMod m → Equiv.Perm (ZMod P)) (k : ZMod m) (r : ZMod P)
    (hcomm : ∀ ℓ : ZMod m, Commute (f ℓ) (g (k - ℓ)) ∧ Commute (f ℓ) (g (k - 1 - ℓ)))
    (hdist : HasDistinctUTCBCRowsZ f g k) :
    (utcbcTannerWalkX f g k r hcomm).IsCycle ∧
      (∀ t : Fin (2 * m),
        (∃ x, utcbcTannerSeqX f g k r (2 * t.val) =
          Sum.inr ((utcbcBlockCycleX hm k).colIdx t, x)) ∧
        (∃ y, utcbcTannerSeqX f g k r (2 * t.val + 1) =
          Sum.inl ((utcbcBlockCycleX hm k).rowIdx t, y))) ∧
      {q | Sum.inr q ∈ (utcbcTannerWalkX f g k r hcomm).support} =
        Set.range (utcbcColEmbedX (dualPermSeq g) (dualPermSeq f) k r) ∧
      {p | Sum.inl p ∈ (utcbcTannerWalkX f g k r hcomm).support} =
        Set.range (utcbcRowEmbedZ (dualPermSeq g) (dualPermSeq f) k r
          ((hasDistinctUTCBCRowsZ_iff f g k).mp hdist)) := by
  let hdist' := (hasDistinctUTCBCRowsZ_iff f g k).mp hdist
  obtain ⟨_, hblk, hcol, hrow⟩ := utcbcTannerWalkZ_isCycle_and_support hm
    (dualPermSeq g) (dualPermSeq f) k r (dual_comm_of_utcbcX f g k hcomm) hdist'
  have hsup_eq : (utcbcTannerWalkX f g k r hcomm).support =
      (utcbcTannerWalkZ (dualPermSeq g) (dualPermSeq f) k r
        (dual_comm_of_utcbcX f g k hcomm)).support := by
    rw [utcbcTannerWalkX, utcbcTannerWalkZ, SimpleGraph.Walk.support_copy,
      SimpleGraph.Walk.support_copy, seqWalk_support, seqWalk_support]; rfl
  have hcyc : (utcbcTannerWalkX f g k r hcomm).IsCycle := by
    rw [utcbcTannerWalkX]
    exact isCycle_seqWalk_of_inj (utcbcTannerSeqX f g k r) (utcbcTannerSeqX_adj f g k r hcomm)
      0 (4 * m) (by omega) (Nat.zero_le _) _ _
      (fun a b ha hb h ↦ utcbcTannerSeqZ_inj hm (dualPermSeq g) (dualPermSeq f) k r hdist'
        (by omega) (by omega) (by simpa [utcbcTannerSeqX] using h))
  exact ⟨hcyc,
    fun t ↦ by simpa [utcbcTannerSeqX, utcbcBlockCycleZ_eq_utcbcBlockCycleX] using hblk t,
    by simpa [hsup_eq] using hcol, by simpa [hsup_eq] using hrow⟩
end Theorem4

section ExampleTheorem4
/-- `(example3F, example3G)` satisfies `HasDistinctUTCBCRows` at $k = 0$. -/
theorem hasDistinctUTCBCRows_example3_zero : HasDistinctUTCBCRows example3F example3G 0 := by
  rw [hasDistinctUTCBCRows_iff]; intro j r ℓ₁ ℓ₂ heq
  simp only [example3F_inv_apply, example3G_inv_apply] at heq
  revert j r ℓ₁ ℓ₂ heq; decide

/-- Concrete active column and check-row coordinate vectors for `\label{023404_18May25}`
($k = 0, r = 7$, `main.tex:1334–1349`): $c_L = (0, 4, 1)$, $c_R = (0, 2, 0)$,
$r_0 = (5, 1, 4)$, $r_1 = (7, 1, 2)$, $s_0 = (5, 4, 1)$, $s_1 = (1, 7, 2)$. -/
theorem example_utcbc_indices :
    (fun i : Fin 3 ↦ utcbcColL example3F 0 7 (i.val : ZMod 3)) = ![0, 4, 1] ∧
      (fun i : Fin 3 ↦ utcbcColR example3G 0 7 (i.val : ZMod 3)) = ![0, 2, 0] ∧
      (fun i : Fin 3 ↦ utcbcRowL example3F example3G 0 7 0 (i.val : ZMod 3)) = ![5, 1, 4] ∧
      (fun i : Fin 3 ↦ utcbcRowL example3F example3G 0 7 1 (i.val : ZMod 3)) = ![7, 1, 2] ∧
      (fun i : Fin 3 ↦ utcbcRowR example3F example3G 0 7 0 (i.val : ZMod 3)) = ![5, 4, 1] ∧
      (fun i : Fin 3 ↦ utcbcRowR example3F example3G 0 7 1 (i.val : ZMod 3)) = ![1, 7, 2] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (ext i; simp only [utcbcColL_apply, utcbcColR_apply, utcbcRowL_apply, utcbcRowR_apply,
      example3F_inv_apply, example3G_inv_apply]; revert i; decide)
end ExampleTheorem4

end Papers.arxiv_2506_15636

end
