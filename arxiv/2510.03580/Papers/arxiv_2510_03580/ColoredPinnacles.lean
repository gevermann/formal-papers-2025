module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaron Burnham-Schmidt, Nicolle González,
   "Pinnacles for complex reflection groups", arXiv:2510.03580,
   https://arxiv.org/abs/2510.03580, DOI: https://doi.org/10.1016/j.disc.2026.115222. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_03580.Witness

/-!
# Colored Pinnacle Sets, Alphabet Lifting, and Witness Examples

Colored subsets $S = \pi_i(S)$, alphabet lifting `liftFinset` realizing every colored set as an
admissible pinnacle set in $\Z_m \wr S_N$ (`N = 2n + 1`), direct admissibility for $i < m - 1$
and `#P ≤ ⌊(n - 1) / 2⌋`, and concrete witness/example verifications (including Figures 1 and 2
and `\label{ex:witness}`), under standard Lean axioms.

## Main declarations

- `IsColored`, `WreathElem.lift`, `liftFinset`,
  `liftFinset_two_mul_add_one_mem_apsAllFinset_of_isColored`,
  `exists_liftFinset_mem_apsAllFinset_of_isColored`, `mem_apsFinset_of_subset_expOf`.
- `empty_mem_apsAllFinset_witness`, `example_inadmissible_not_mem_apsAllFinset`,
  `example_canonicalWitness_three_ten`, `example_colored_lift_six_thirteen`,
  `example_witness_four_ten_wraps`, `example_witness_five_ten`,
  `example_signed_sharpness_not_mem_apsAllFinset`.

## Source correspondence

Corresponds to Section 2 of `Arxiv.tex` (`arXiv:2510.03580`,
lines 224–327, 394–504, 523–557; `\label{fig:witness}`, `\label{ex:noncanonical witness}`,
`\label{ex:witness}`, `\label{ex:trivial}`, `\label{ex:inadmissible}`,
`\label{fig:canonicalwitness}`, `\label{prop:colored}`, `\label{cor:signed}`).
In `\label{ex:witness}` (`Arxiv.tex` lines 305–318, 404–414), $\xi^4 = \xi^0$ wraps in
$\Z_4 \wr S_{10}$ (`example_witness_four_ten_wraps`), and even in $\Z_5 \wr S_{10}$ the second
displayed permutation $\sigma$ has $\Pin(\sigma) = \{\xi^3(5), \xi^2(2)\} \ne P$ while $w$
and $\omega_P$ realize $P$ (`example_witness_five_ten`).
-/

@[expose] public section

namespace Papers.arxiv_2510_03580

open ComplexReflectionGroup

section ColoredAndSigned

/-- A subset $S \subseteq I_n^m$ is *colored* if all of its elements lie in a single
root-exponent slice $\pi_i(S)$ (`Arxiv.tex` lines 523–525). -/
def IsColored {m n : ℕ} (S : Finset (WreathElem m n)) : Prop :=
  ∃ i : Fin m, S = piSlice i S

theorem isColored_def {m n : ℕ} (S : Finset (WreathElem m n)) :
    IsColored S ↔ ∃ i : Fin m, S = piSlice i S := Iff.rfl

@[simp, grind =] theorem isColored_iff {m n : ℕ} (S : Finset (WreathElem m n)) :
    IsColored S ↔ ∃ i : Fin m, S = piSlice i S := Iff.rfl

/-- `IsColored S` holds iff some root exponent `i : Fin m` occurs for every element of `S`. -/
theorem isColored_iff_exists_forall_expOf_eq {m n : ℕ} (S : Finset (WreathElem m n)) :
    IsColored S ↔ ∃ i : Fin m, ∀ z ∈ S, z.expOf = i := by
  rw [isColored_iff]
  refine exists_congr fun i ↦ ⟨fun h z hz ↦ ?_, fun h ↦ ?_⟩
  · rw [h] at hz; exact (mem_piSlice_iff.mp hz).2
  · ext z; rw [mem_piSlice_iff]; exact ⟨fun hz ↦ ⟨hz, h z hz⟩, fun ⟨hz, _⟩ ↦ hz⟩

/-- When `0 < m`, `S` is colored iff all elements of `S` share the same root exponent. -/
theorem isColored_iff_forall_expOf_eq {m n : ℕ} (hm : 0 < m) (S : Finset (WreathElem m n)) :
    IsColored S ↔ ∀ z₁ ∈ S, ∀ z₂ ∈ S, z₁.expOf = z₂.expOf := by
  rw [isColored_iff_exists_forall_expOf_eq]
  constructor
  · rintro ⟨i, hi⟩ z₁ hz₁ z₂ hz₂; rw [hi z₁ hz₁, hi z₂ hz₂]
  · intro hall
    by_cases hne : S.Nonempty
    · rcases hne with ⟨z₀, hz₀⟩; exact ⟨z₀.expOf, fun z hz ↦ hall z hz z₀ hz₀⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hne; subst hne
      exact ⟨⟨0, hm⟩, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩

namespace WreathElem

/-- Norm-preserving, order-preserving embedding `WreathElem m n ↪o WreathElem m N` induced by
`Fin.castLE hle` for `n ≤ N`. -/
noncomputable def lift {m n N : ℕ} (hle : n ≤ N) : WreathElem m n ↪o WreathElem m N where
  toFun z := mk z.expOf (Fin.castLE hle z.coordOf)
  inj' z₁ z₂ h := by
    have hm : 0 < m := z₁.expOf.pos
    have hp := mk_eq_mk_iff.mp h
    rw [← mk_expOf_coordOf hm z₁, ← mk_expOf_coordOf hm z₂, hp.1, Fin.castLE_inj.mp hp.2]
  map_rel_iff' {z₁ z₂} := by
    have hm : 0 < m := z₁.expOf.pos
    change mk z₁.expOf (Fin.castLE hle z₁.coordOf) ≤ mk z₂.expOf (Fin.castLE hle z₂.coordOf) ↔
      z₁ ≤ z₂
    rw [mk_le_mk_iff hm, le_iff]
    simp only [Fin.le_def, Fin.val_castLE]

theorem lift_def {m n N : ℕ} (hle : n ≤ N) (z : WreathElem m n) :
    lift hle z = mk z.expOf (Fin.castLE hle z.coordOf) := rfl

@[simp, grind =] theorem lift_val {m n N : ℕ} (hle : n ≤ N) (z : WreathElem m n) :
    ((lift hle z : WreathElem m N) : ℂ) = (z : ℂ) := by
  rw [lift_def, val_mk, wreathBaseElem_def, Fin.val_castLE, ← wreathBaseElem_def,
    wreathBaseElem_expOf_coordOf]

@[simp, grind =] theorem expOf_lift {m n N : ℕ} (hle : n ≤ N) (z : WreathElem m n) :
    (lift hle z).expOf = z.expOf := by
  rw [lift_def, expOf_mk z.expOf.pos]

@[simp, grind =] theorem coordOf_lift {m n N : ℕ} (hle : n ≤ N) (z : WreathElem m n) :
    (lift hle z).coordOf = Fin.castLE hle z.coordOf := by
  rw [lift_def, coordOf_mk z.expOf.pos]

@[simp, grind =] theorem lift_mk {m n N : ℕ} (hle : n ≤ N) (a : Fin m) (x : Fin n) :
    lift hle (mk a x) = mk a (Fin.castLE hle x) := by
  have hm : 0 < m := a.pos
  rw [lift_def, expOf_mk hm, coordOf_mk hm]

end WreathElem

/-- Lifting a finset `S : Finset (WreathElem m n)` into `Finset (WreathElem m N)` along
`hle : n ≤ N`. -/
noncomputable def liftFinset {m n N : ℕ} (hle : n ≤ N) (S : Finset (WreathElem m n)) :
    Finset (WreathElem m N) :=
  S.map (WreathElem.lift hle).toEmbedding

theorem liftFinset_def {m n N : ℕ} (hle : n ≤ N) (S : Finset (WreathElem m n)) :
    liftFinset hle S = S.map (WreathElem.lift hle).toEmbedding := rfl

@[simp, grind =] theorem mem_liftFinset_iff {m n N : ℕ} {hle : n ≤ N}
    {S : Finset (WreathElem m n)} {y : WreathElem m N} :
    y ∈ liftFinset hle S ↔ ∃ z ∈ S, WreathElem.lift hle z = y := by
  rw [liftFinset_def, Finset.mem_map]; rfl

@[simp, grind =] theorem card_liftFinset {m n N : ℕ} (hle : n ≤ N)
    (S : Finset (WreathElem m n)) : (liftFinset hle S).card = S.card :=
  Finset.card_map _

/-- Explicit `N = 2 * n + 1` witness for `\label{prop:colored}`: lifting any colored set
$S \subseteq I_n^m$ to $I_{2n+1}^m$ produces an admissible pinnacle set in $\APS(m, 2n + 1)$. -/
theorem liftFinset_two_mul_add_one_mem_apsAllFinset_of_isColored {m n : ℕ} (hm : 0 < m)
    {S : Finset (WreathElem m n)} (hS : IsColored S) :
    liftFinset (by omega : n ≤ 2 * n + 1) S ∈ apsAllFinset m (2 * n + 1) := by
  let N := 2 * n + 1
  have hN : n ≤ N := by omega
  let P := liftFinset hN S
  rcases (isColored_iff_exists_forall_expOf_eq S).mp hS with ⟨a, ha⟩
  have hP_exp : ∀ y ∈ P, y.expOf = a := fun y hy ↦ by
    rcases mem_liftFinset_iff.mp hy with ⟨z, hz, rfl⟩
    rw [WreathElem.expOf_lift, ha z hz]
  have hP_coord : ∀ y ∈ P, y.coordOf.val < n := fun y hy ↦ by
    rcases mem_liftFinset_iff.mp hy with ⟨z, _, rfl⟩
    rw [WreathElem.coordOf_lift, Fin.val_castLE]; exact z.coordOf.isLt
  have hP_slice : P = piSlice a P := by
    ext y; rw [mem_piSlice_iff]; exact ⟨fun hy ↦ ⟨hy, hP_exp y hy⟩, fun ⟨hy, _⟩ ↦ hy⟩
  have hcard_norm : (wNormSet P).card = P.card := by rw [hP_slice]; exact card_wNormSet_piSlice a P
  have hwNorm_sub : wNormSet P ⊆ Finset.univ.filter fun x : Fin N ↦ x.val < n := fun x hx ↦ by
    rcases mem_wNormSet_iff.mp hx with ⟨y, hy, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP_coord y hy⟩
  have hP_le_n : P.card ≤ n := by
    rw [← hcard_norm]
    refine (Finset.card_le_card hwNorm_sub).trans ?_
    have himg : Finset.univ.image (Fin.castLE hN) =
        Finset.univ.filter fun x : Fin N ↦ x.val < n := by
      ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
      exact ⟨fun ⟨u, hu⟩ ↦ hu ▸ u.isLt, fun hx ↦ ⟨⟨x.val, hx⟩, Fin.ext rfl⟩⟩
    rw [← himg, Finset.card_image_of_injective _ (Fin.castLE_injective hN), Finset.card_univ,
      Fintype.card_fin]
  have hbound : ∀ (i : Fin P.card) (hi1 : i.val + 1 < N - P.card),
      WreathElem.mk ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ (valleyCoord P hcard_norm ⟨i.val + 1, hi1⟩) <
        P.orderEmbOfFin rfl i := by
    intro i hi1
    let q := P.orderEmbOfFin rfl i
    change _ < q
    have hq_mem : q ∈ P := Finset.orderEmbOfFin_mem P rfl i
    conv_rhs => rw [← WreathElem.mk_expOf_coordOf hm q]
    rw [WreathElem.mk_lt_mk_iff hm, hP_exp q hq_mem]
    by_cases ha_lt : a.val < m - 1
    · exact Or.inl (Fin.mk_lt_mk.mpr ha_lt)
    · have ha_eq : a = ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ := Fin.ext (by simp; omega)
      refine Or.inr ⟨ha_eq.symm, Fin.lt_def.mpr (lt_of_lt_of_le (hP_coord q hq_mem) ?_)⟩
      have hn0 : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) (hP_coord q hq_mem)
      let tailVals : Finset (Fin N) := Finset.univ.filter fun x : Fin N ↦ n ≤ x.val
      have htail_card : tailVals.card = n + 1 := by
        let g : Fin (n + 1) → Fin N := fun t ↦ ⟨n + t.val, by omega⟩
        have hg_inj : Function.Injective g := fun _ _ h ↦
          Fin.ext (by have := congrArg Fin.val h; dsimp only [g] at this; omega)
        have himg : Finset.univ.image g = tailVals := by
          ext x
          simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, tailVals]
          exact ⟨fun ⟨t, ht⟩ ↦ ht ▸ by dsimp only [g]; omega,
            fun hx ↦ ⟨⟨x.val - n, by omega⟩, Fin.ext (by dsimp only [g]; omega)⟩⟩
        rw [← himg, Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_fin]
      have hlt_qtop := lt_valleyCoord_of_card_above P hcard_norm ⟨i.val + 1, hi1⟩
        ⟨n - 1, by omega⟩ (by rw [htail_card]; simp only; omega) fun x hx ↦ by
        have hxn : n ≤ x.val := (Finset.mem_filter.mp hx).2
        have hx_notMem : x ∉ wNormSet P := fun hxm ↦ by
          rcases mem_wNormSet_iff.mp hxm with ⟨y, hy, rfl⟩
          have hylt := hP_coord y hy; omega
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx_notMem⟩, Fin.lt_def.mpr (by dsimp; omega)⟩
      have hval : n - 1 < (valleyCoord P hcard_norm ⟨i.val + 1, hi1⟩).val := by
        have h' := Fin.lt_def.mp hlt_qtop
        dsimp only at h'
        exact h'
      omega
  exact mem_apsAllFinset_iff.mpr ⟨hm, interleavePerm hm P hcard_norm (by omega),
    pin_interleavePerm_eq hm P hcard_norm (by omega) hbound⟩

/-- Every colored set $S \subseteq I_n^m$ lifts to an admissible pinnacle set in $\APS(m, N)$ for
some $N \ge n$ (`\label{prop:colored}`). -/
theorem exists_liftFinset_mem_apsAllFinset_of_isColored {m n : ℕ} (hm : 0 < m)
    {S : Finset (WreathElem m n)} (hS : IsColored S) :
    ∃ (N : ℕ) (hN : n ≤ N), liftFinset hN S ∈ apsAllFinset m N :=
  ⟨2 * n + 1, by omega, liftFinset_two_mul_add_one_mem_apsAllFinset_of_isColored hm hS⟩

/-- Any subset $P \subseteq \xi^i[n]$ with $i < m - 1$ and $\#P \le \lfloor (n - 1) / 2 \rfloor$
is admissible of cardinality $\#P$. -/
theorem mem_apsFinset_of_eq_piSlice {m n : ℕ} (hm : 0 < m) {i : Fin m}
    (hi : i.val < m - 1) {P : Finset (WreathElem m n)}
    (hslice : P = piSlice i P) (hcard : P.card ≤ (n - 1) / 2) :
    P ∈ apsFinset m n P.card := by
  by_cases hn : 0 < n
  · have h2P : 2 * P.card + 1 ≤ n := by omega
    have hcard_norm : (wNormSet P).card = P.card := by rw [hslice]; exact card_wNormSet_piSlice i P
    have hbound : ∀ (j : Fin P.card) (hj1 : j.val + 1 < n - P.card),
        WreathElem.mk ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩
          (valleyCoord P hcard_norm ⟨j.val + 1, hj1⟩) < P.orderEmbOfFin rfl j := by
      intro j hj1
      let q := P.orderEmbOfFin rfl j
      change _ < q
      have hq_mem : q ∈ P := Finset.orderEmbOfFin_mem P rfl j
      rw [hslice] at hq_mem
      conv_rhs => rw [← WreathElem.mk_expOf_coordOf hm q]
      rw [WreathElem.mk_lt_mk_iff hm, (mem_piSlice_iff.mp hq_mem).2]
      exact Or.inl (Fin.mk_lt_mk.mpr hi)
    exact mem_apsFinset_iff.mpr ⟨hm, le_rfl, interleavePerm hm P hcard_norm (by omega),
      pin_interleavePerm_eq hm P hcard_norm h2P hbound⟩
  · have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn; subst hn0
    have hP0 : P = ∅ := by ext z; exact Fin.elim0 z.coordOf
    subst hP0; exact empty_mem_apsFinset hm

/-- For any $i < m - 1$ and $P \subseteq \xi^i[n]$ with $\#P \le \lfloor (n - 1) / 2 \rfloor$,
we have $P \in \APS_{\#P}(m, n)$ (`\label{cor:signed}`, natural generality `0 ≤ i < m - 1`). -/
theorem mem_apsFinset_of_subset_expOf {m n : ℕ} (hm : 0 < m) {i : Fin m}
    (hi : i.val < m - 1) {P : Finset (WreathElem m n)}
    (hP : P ⊆ Finset.univ.filter fun z : WreathElem m n ↦ z.expOf = i)
    (hcard : P.card ≤ (n - 1) / 2) :
    P ∈ apsFinset m n P.card := by
  have hslice : P = piSlice i P := by
    ext z; rw [mem_piSlice_iff]
    exact ⟨fun hz ↦ ⟨hz, (Finset.mem_filter.mp (hP hz)).2⟩, fun ⟨hz, _⟩ ↦ hz⟩
  exact mem_apsFinset_of_eq_piSlice hm hi hslice hcard

/-- Bound-parameterized variant of `mem_apsFinset_of_subset_expOf`: if `P.card ≤ d`, then
$P \in \APS_d(m, n)$. -/
theorem mem_apsFinset_of_subset_expOf_le {m n d : ℕ} (hm : 0 < m) {i : Fin m}
    (hi : i.val < m - 1) {P : Finset (WreathElem m n)}
    (hP : P ⊆ Finset.univ.filter fun z : WreathElem m n ↦ z.expOf = i)
    (hcard : P.card ≤ (n - 1) / 2) (hd : P.card ≤ d) :
    P ∈ apsFinset m n d :=
  apsFinset_mono hd (mem_apsFinset_of_subset_expOf hm hi hP hcard)

end ColoredAndSigned

section Witnesses

/-- Source witness `\label{ex:trivial}`: for any `0 < m` and `n`, the empty set is an admissible
pinnacle set in $\APS(m, n)$ witnessed by the identity permutation. -/
theorem empty_mem_apsAllFinset_witness {m n : ℕ} (hm : 0 < m) :
    (∅ : Finset (WreathElem m n)) ∈ apsAllFinset m n :=
  apsFinset_subset_apsAllFinset m n 0 (empty_mem_apsFinset hm)

/-- Source witness `\label{ex:inadmissible}`: $S = \{\xi^4(3), \xi^2(3), \xi^0(1)\}$ is not
admissible in $\Z_5 \wr S_7$ because two distinct elements share norm coordinate $3$. -/
theorem example_inadmissible_not_mem_apsAllFinset :
    ({WreathElem.mk (4 : Fin 5) (2 : Fin 7),
      WreathElem.mk (2 : Fin 5) (2 : Fin 7),
      WreathElem.mk (0 : Fin 5) (0 : Fin 7)} : Finset (WreathElem 5 7)) ∉
      apsAllFinset 5 7 := by
  intro hmem
  have hne : WreathElem.mk (4 : Fin 5) (2 : Fin 7) ≠ WreathElem.mk (2 : Fin 5) (2 : Fin 7) := by
    rw [ne_eq, WreathElem.mk_eq_mk_iff]; rintro ⟨h, _⟩; exact absurd h (by decide)
  have hcoord := coordOf_ne_of_ne_of_mem_apsAllFinset hmem (by simp) (by simp) hne
  rw [WreathElem.coordOf_mk (by decide : 0 < 5),
    WreathElem.coordOf_mk (by decide : 0 < 5)] at hcoord
  exact hcoord rfl

/-- Source witness (`Arxiv.tex` lines 299–303, 394–402):
$P = \{\xi^1(3) \prec \xi^0(5) \prec \xi^0(2)\} \in \APS_3(3, 10)$ is admissible, and its
canonical witness has $\Pin(\omega_P) = P$ and root-exponent sum $\varepsilon_{\omega_P} = 15$. -/
theorem example_canonicalWitness_three_ten :
    let P : Finset (WreathElem 3 10) :=
      {WreathElem.mk 1 2, WreathElem.mk 0 4, WreathElem.mk 0 1}
    ∃ hP : P ∈ apsAllFinset 3 10,
      EquivariantWreathPerm.pin (by decide : 0 < 3) (canonicalWitness (by decide : 0 < 3) P hP) =
        P ∧
      epsilonSum (by decide : 0 < 3) (canonicalWitness (by decide : 0 < 3) P hP) = 15 := by
  have hm : 0 < 3 := by decide
  let P : Finset (WreathElem 3 10) := {WreathElem.mk 1 2, WreathElem.mk 0 4, WreathElem.mk 0 1}
  let exp10 : Fin 10 → Fin 3 := fun k ↦ match k.val with
    | 9 => 0 | 8 => 0 | 7 => 0 | 6 => 1 | 5 => 2 | 4 => 1 | 3 => 2 | 2 => 1 | 1 => 0 | _ => 1
  let crd10 : Fin 10 → Fin 10 := fun k ↦ match k.val with
    | 9 => 0 | 8 => 3 | 7 => 1 | 6 => 6 | 5 => 8 | 4 => 2 | 3 => 9 | 2 => 7 | 1 => 4 | _ => 5
  let inv10 : Fin 10 → Fin 10 := fun c ↦ match c.val with
    | 0 => 9 | 3 => 8 | 1 => 7 | 6 => 6 | 8 => 5 | 2 => 4 | 9 => 3 | 7 => 2 | 4 => 1 | _ => 0
  have hcrd_inj : Function.Injective crd10 := fun k₁ k₂ h ↦ by
    have hinv : ∀ k : Fin 10, inv10 (crd10 k) = k := fun k ↦ by fin_cases k <;> rfl
    rw [← hinv k₁, ← hinv k₂, h]
  let f : Fin 10 → WreathElem 3 10 := fun k ↦ WreathElem.mk (exp10 k) (crd10 k)
  have hf : Function.Injective fun k ↦ (f k).coordOf := fun k₁ k₂ h ↦
    hcrd_inj (by simpa only [f, WreathElem.coordOf_mk hm] using h)
  let w := EquivariantWreathPerm.ofBaseFn hm f hf
  have hpeak_iff : ∀ k : Fin 10,
      EquivariantWreathPerm.IsPeakAt hm w k ↔ k.val = 7 ∨ k.val = 4 ∨ k.val = 1 := fun k ↦ by
    rw [EquivariantWreathPerm.isPeakAt_iff]
    fin_cases k <;> simp only [w, ofBaseFn_apply_baseElem, f, WreathElem.mk_lt_mk_iff hm] <;>
      decide
  have hw_pin : EquivariantWreathPerm.pin hm w = P := by
    ext z; rw [EquivariantWreathPerm.mem_pin_iff]
    constructor
    · rintro ⟨k, hk, rfl⟩
      rcases (hpeak_iff k).mp hk with h | h | h
      · have hk7 : k = 7 := Fin.ext h
        rw [hk7, ofBaseFn_apply_baseElem]; simp [f, exp10, crd10, P]
      · have hk4 : k = 4 := Fin.ext h
        rw [hk4, ofBaseFn_apply_baseElem]; simp [f, exp10, crd10, P]
      · have hk1 : k = 1 := Fin.ext h
        rw [hk1, ofBaseFn_apply_baseElem]; simp [f, exp10, crd10, P]
    · intro hz; simp only [P, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · refine ⟨4, (hpeak_iff 4).mpr (Or.inr (Or.inl rfl)), ?_⟩
        rw [ofBaseFn_apply_baseElem]; rfl
      · refine ⟨1, (hpeak_iff 1).mpr (Or.inr (Or.inr rfl)), ?_⟩
        rw [ofBaseFn_apply_baseElem]; rfl
      · refine ⟨7, (hpeak_iff 7).mpr (Or.inl rfl), ?_⟩
        rw [ofBaseFn_apply_baseElem]; rfl
  have hP : P ∈ apsAllFinset 3 10 := mem_apsAllFinset_iff.mpr ⟨hm, w, hw_pin⟩
  refine ⟨hP, pin_canonicalWitness hm P hP, ?_⟩
  rw [epsilonSum_canonicalWitness hm P hP]
  have h12 : WreathElem.mk (1 : Fin 3) (2 : Fin 10) ∉
      ({WreathElem.mk 0 4, WreathElem.mk 0 1} : Finset (WreathElem 3 10)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, WreathElem.mk_eq_mk_iff]; decide
  have h04 : WreathElem.mk (0 : Fin 3) (4 : Fin 10) ≠ WreathElem.mk 0 1 := by
    rw [ne_eq, WreathElem.mk_eq_mk_iff]; decide
  have hP_card : P.card = 3 := by
    rw [Finset.card_insert_of_notMem h12, Finset.card_pair h04]
  have hsum : ∑ z ∈ P, z.expOf.val = 1 := by
    simp only [P]
    rw [Finset.sum_insert h12, Finset.sum_pair h04,
      WreathElem.expOf_mk hm, WreathElem.expOf_mk hm, WreathElem.expOf_mk hm]
    rfl
  rw [hP_card, hsum]

/-- Source witness (`Arxiv.tex` lines 539–550) and negative admissibility test:
$S = \{\xi^2(6), \xi^2(2), \xi^2(3)\} \subseteq I_6^4$ is colored, is NOT admissible in
$\Z_4 \wr S_6$ (since $\#S = 3 > \lfloor 5 / 2 \rfloor = 2$), and lifts to an admissible pinnacle
set in $\Z_4 \wr S_{13}$. -/
theorem example_colored_lift_six_thirteen :
    IsColored ({WreathElem.mk (2 : Fin 4) (5 : Fin 6), WreathElem.mk 2 1,
      WreathElem.mk 2 2} : Finset (WreathElem 4 6)) ∧
    ({WreathElem.mk (2 : Fin 4) (5 : Fin 6), WreathElem.mk 2 1,
      WreathElem.mk 2 2} : Finset (WreathElem 4 6)) ∉ apsAllFinset 4 6 ∧
    liftFinset (by decide : 6 ≤ 13) ({WreathElem.mk (2 : Fin 4) (5 : Fin 6), WreathElem.mk 2 1,
      WreathElem.mk 2 2} : Finset (WreathElem 4 6)) ∈ apsAllFinset 4 13 := by
  have hm : 0 < 4 := by decide
  have hcol : IsColored ({WreathElem.mk (2 : Fin 4) (5 : Fin 6), WreathElem.mk 2 1,
      WreathElem.mk 2 2} : Finset (WreathElem 4 6)) := by
    rw [isColored_iff_exists_forall_expOf_eq]
    refine ⟨2, fun z hz ↦ ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> exact WreathElem.expOf_mk hm _ _
  have h5 : WreathElem.mk (2 : Fin 4) (5 : Fin 6) ∉
      ({WreathElem.mk 2 1, WreathElem.mk 2 2} : Finset (WreathElem 4 6)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, WreathElem.mk_eq_mk_iff]; decide
  have h12 : WreathElem.mk (2 : Fin 4) (1 : Fin 6) ≠ WreathElem.mk 2 2 := by
    rw [ne_eq, WreathElem.mk_eq_mk_iff]; decide
  have hcard : ({WreathElem.mk (2 : Fin 4) (5 : Fin 6), WreathElem.mk 2 1,
      WreathElem.mk 2 2} : Finset (WreathElem 4 6)).card = 3 := by
    rw [Finset.card_insert_of_notMem h5, Finset.card_pair h12]
  have hnot : ({WreathElem.mk (2 : Fin 4) (5 : Fin 6), WreathElem.mk 2 1,
      WreathElem.mk 2 2} : Finset (WreathElem 4 6)) ∉ apsAllFinset 4 6 := fun hmem ↦ by
    have hle := card_le_of_mem_apsAllFinset hmem; omega
  have h13 : 2 * 6 + 1 = 13 := rfl
  have hlift := liftFinset_two_mul_add_one_mem_apsAllFinset_of_isColored hm hcol
  refine ⟨hcol, hnot, ?_⟩
  simpa only [h13] using hlift

/-- Sharpness negative test for `\label{cor:signed}`: the bound `i.val < m - 1` cannot be
relaxed to `i.val = m - 1`, as `{\xi^1(3)} ⊆ \xi^1[3]` in `I_3^2` satisfies `#P = 1 ≤ (3 - 1)/2`
yet is not admissible in $\Z_2 \wr S_3$. -/
theorem example_signed_sharpness_not_mem_apsAllFinset :
    ({WreathElem.mk (1 : Fin 2) (2 : Fin 3)} : Finset (WreathElem 2 3)) ∉ apsAllFinset 2 3 := by
  intro hmem
  rcases mem_apsAllFinset_iff.mp hmem with ⟨hm, w, hw⟩
  have hmin : WreathElem.mk (1 : Fin 2) (2 : Fin 3) ∈ EquivariantWreathPerm.pin hm w := by
    rw [hw]; exact Finset.mem_singleton_self _
  rcases (EquivariantWreathPerm.mem_pin_iff hm w _).mp hmin with ⟨k, hk, hwk⟩
  have hlt := ((EquivariantWreathPerm.isPeakAt_iff hm w k).mp hk).2.choose_spec.1
  rw [hwk] at hlt
  let u := w.1 (WreathElem.baseElem hm ⟨k.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩)
  change u < WreathElem.mk (1 : Fin 2) (2 : Fin 3) at hlt
  rw [← WreathElem.mk_expOf_coordOf hm u, WreathElem.mk_lt_mk_iff hm] at hlt
  rcases hlt with hexp | ⟨_, hcoord⟩
  · have : 1 < u.expOf.val := hexp; omega
  · have : 2 < u.coordOf.val := hcoord; omega

private def witnessExCrd (k : Fin 10) : Fin 10 := match k.val with
  | 9 => 6 | 8 => 1 | 7 => 5 | 6 => 2 | 5 => 3 | 4 => 4 | 3 => 0 | 2 => 7 | 1 => 8 | _ => 9

private def witnessExInv (c : Fin 10) : Fin 10 := match c.val with
  | 6 => 9 | 1 => 8 | 5 => 7 | 2 => 6 | 3 => 5 | 4 => 4 | 0 => 3 | 7 => 2 | 8 => 1 | _ => 0

private lemma witnessExCrd_injective : Function.Injective witnessExCrd := fun k₁ k₂ h ↦ by
  have hinv : ∀ k : Fin 10, witnessExInv (witnessExCrd k) = k := fun k ↦ by fin_cases k <;> rfl
  rw [← hinv k₁, ← hinv k₂, h]

/-- Source witness `\label{ex:witness}` (`Arxiv.tex` lines 305–318, 404–414) at $m = 5, n = 10$:
for $P = \{\xi^4(3) \prec \xi^3(5) \prec \xi^2(2)\} \subset I_{10}^5$, $w$ witnesses
$P \in \APS_3(5, 10)$, `canonicalWitness` realizes $P$, and the source's $\sigma$ (line 316) has
$\Pin(\sigma) = \{\xi^3(5), \xi^2(2)\} \ne P$ because $\xi^4(3) \prec \xi^4(1) \prec \xi^1(7)$. -/
theorem example_witness_five_ten :
    let P : Finset (WreathElem 5 10) :=
      {WreathElem.mk 4 2, WreathElem.mk 3 4, WreathElem.mk 2 1}
    WreathElem.mk (4 : Fin 5) (2 : Fin 10) < WreathElem.mk 3 4 ∧
      WreathElem.mk (3 : Fin 5) (4 : Fin 10) < WreathElem.mk 2 1 ∧
      P ∈ apsFinset 5 10 3 ∧
      (∃ hP : P ∈ apsAllFinset 5 10,
        EquivariantWreathPerm.pin (Nat.succ_pos 4)
            (canonicalWitness (Nat.succ_pos 4) P hP) = P) ∧
      (∃ σ : EquivariantWreathPerm 5 10,
        σ.1 (WreathElem.baseElem (Nat.succ_pos 4) 2) = WreathElem.mk 4 2 ∧
        σ.1 (WreathElem.baseElem (Nat.succ_pos 4) 1) = WreathElem.mk 4 0 ∧
        EquivariantWreathPerm.pin (Nat.succ_pos 4) σ =
          {WreathElem.mk 3 4, WreathElem.mk 2 1}) := by
  have hm : 0 < 5 := Nat.succ_pos 4
  let P : Finset (WreathElem 5 10) := {WreathElem.mk 4 2, WreathElem.mk 3 4, WreathElem.mk 2 1}
  let expW : Fin 10 → Fin 5 := fun k ↦ match k.val with
    | 8 => 2 | 4 => 3 | _ => 4
  let fW : Fin 10 → WreathElem 5 10 := fun k ↦ WreathElem.mk (expW k) (witnessExCrd k)
  have hfW : Function.Injective fun j ↦ (fW j).coordOf := fun _ _ h ↦
    witnessExCrd_injective (by simpa only [fW, WreathElem.coordOf_mk hm] using h)
  let w := EquivariantWreathPerm.ofBaseFn hm fW hfW
  have hw_apply : ∀ k : Fin 10,
      w.1 (WreathElem.baseElem hm k) = WreathElem.mk (expW k) (witnessExCrd k) :=
    fun k ↦ ofBaseFn_apply_baseElem hm fW hfW k
  have hpeakW : ∀ k : Fin 10,
      EquivariantWreathPerm.IsPeakAt hm w k ↔ k.val = 8 ∨ k.val = 6 ∨ k.val = 4 := fun k ↦ by
    rw [EquivariantWreathPerm.isPeakAt_iff]
    simp only [hw_apply, WreathElem.mk_lt_mk_iff hm]
    fin_cases k <;> decide
  have hw_pin : EquivariantWreathPerm.pin hm w = P := by
    ext z; rw [EquivariantWreathPerm.mem_pin_iff]
    constructor
    · rintro ⟨k, hk, rfl⟩
      rcases (hpeakW k).mp hk with h | h | h
      · have hk8 : k = 8 := Fin.ext h; rw [hk8, hw_apply]; simp [expW, witnessExCrd, P]
      · have hk6 : k = 6 := Fin.ext h; rw [hk6, hw_apply]; simp [expW, witnessExCrd, P]
      · have hk4 : k = 4 := Fin.ext h; rw [hk4, hw_apply]; simp [expW, witnessExCrd, P]
    · intro hz; simp only [P, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact ⟨6, (hpeakW 6).mpr (Or.inr (Or.inl rfl)), by rw [hw_apply]; rfl⟩
      · exact ⟨4, (hpeakW 4).mpr (Or.inr (Or.inr rfl)), by rw [hw_apply]; rfl⟩
      · exact ⟨8, (hpeakW 8).mpr (Or.inl rfl), by rw [hw_apply]; rfl⟩
  let expS : Fin 10 → Fin 5 := fun k ↦ match k.val with
    | 9 => 3 | 8 => 4 | 7 => 3 | 6 => 3 | 5 => 3 | 4 => 2 | 3 => 4 | 2 => 4 | 1 => 4 | _ => 1
  let crdS : Fin 10 → Fin 10 := fun k ↦ match k.val with
    | 9 => 8 | 8 => 7 | 7 => 9 | 6 => 4 | 5 => 5 | 4 => 1 | 3 => 3 | 2 => 2 | 1 => 0 | _ => 6
  let invS : Fin 10 → Fin 10 := fun c ↦ match c.val with
    | 8 => 9 | 7 => 8 | 9 => 7 | 4 => 6 | 5 => 5 | 1 => 4 | 3 => 3 | 2 => 2 | 0 => 1 | _ => 0
  have hcrdS : Function.Injective crdS := fun k₁ k₂ h ↦ by
    have hinv : ∀ k : Fin 10, invS (crdS k) = k := fun k ↦ by fin_cases k <;> rfl
    rw [← hinv k₁, ← hinv k₂, h]
  let fS : Fin 10 → WreathElem 5 10 := fun k ↦ WreathElem.mk (expS k) (crdS k)
  have hfS : Function.Injective fun j ↦ (fS j).coordOf := fun _ _ h ↦
    hcrdS (by simpa only [fS, WreathElem.coordOf_mk hm] using h)
  let σ := EquivariantWreathPerm.ofBaseFn hm fS hfS
  have hσ_apply : ∀ k : Fin 10,
      σ.1 (WreathElem.baseElem hm k) = WreathElem.mk (expS k) (crdS k) :=
    fun k ↦ ofBaseFn_apply_baseElem hm fS hfS k
  have hpeakS : ∀ k : Fin 10,
      EquivariantWreathPerm.IsPeakAt hm σ k ↔ k.val = 6 ∨ k.val = 4 := fun k ↦ by
    rw [EquivariantWreathPerm.isPeakAt_iff]
    simp only [hσ_apply, WreathElem.mk_lt_mk_iff hm]
    fin_cases k <;> decide
  have hσ_pin : EquivariantWreathPerm.pin hm σ = {WreathElem.mk 3 4, WreathElem.mk 2 1} := by
    ext z; rw [EquivariantWreathPerm.mem_pin_iff]
    constructor
    · rintro ⟨k, hk, rfl⟩
      rcases (hpeakS k).mp hk with h | h
      · have hk6 : k = 6 := Fin.ext h; rw [hk6, hσ_apply]; simp [expS, crdS]
      · have hk4 : k = 4 := Fin.ext h; rw [hk4, hσ_apply]; simp [expS, crdS]
    · intro hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact ⟨6, (hpeakS 6).mpr (Or.inl rfl), by rw [hσ_apply]; rfl⟩
      · exact ⟨4, (hpeakS 4).mpr (Or.inr rfl), by rw [hσ_apply]; rfl⟩
  have hP_all : P ∈ apsAllFinset 5 10 := mem_apsAllFinset_iff.mpr ⟨hm, w, hw_pin⟩
  have hP_card : P.card ≤ 3 := Finset.card_le_three
  refine ⟨by rw [WreathElem.mk_lt_mk_iff hm]; decide,
    by rw [WreathElem.mk_lt_mk_iff hm]; decide,
    mem_apsFinset_iff.mpr ⟨hm, hP_card, w, hw_pin⟩,
    ⟨hP_all, pin_canonicalWitness hm P hP_all⟩,
    ⟨σ, by rw [hσ_apply]; rfl, by rw [hσ_apply]; rfl, hσ_pin⟩⟩

/-- Wrapping disproof for `\label{ex:witness}` at $m = 4$: reducing $\xi^4 = \xi^0$ in $I_{10}^4$
reverses the ordering $\xi^3(5) \prec \xi^2(2) \prec \xi^0(3)$, and the written permutation $w$ in
$\Z_4 \wr S_{10}$ does not have pinnacle set $\{\xi^0(3), \xi^3(5), \xi^2(2)\}$. -/
theorem example_witness_four_ten_wraps :
    let hm : 0 < 4 := Nat.succ_pos 3
    let expW : Fin 10 → Fin 4 := fun k ↦ match k.val with
      | 8 => 2 | 4 => 3 | _ => 0
    let crdW : Fin 10 → Fin 10 := fun k ↦ match k.val with
      | 9 => 6 | 8 => 1 | 7 => 5 | 6 => 2 | 5 => 3 | 4 => 4 | 3 => 0 | 2 => 7 | 1 => 8 | _ => 9
    WreathElem.mk (3 : Fin 4) (4 : Fin 10) < WreathElem.mk 2 1 ∧
      WreathElem.mk (2 : Fin 4) (1 : Fin 10) < WreathElem.mk 0 2 ∧
      (∃ w : EquivariantWreathPerm 4 10,
        (∀ k : Fin 10, w.1 (WreathElem.baseElem hm k) = WreathElem.mk (expW k) (crdW k)) ∧
        EquivariantWreathPerm.pin hm w ≠
          {WreathElem.mk 0 2, WreathElem.mk 3 4, WreathElem.mk 2 1}) := by
  have hm : 0 < 4 := Nat.succ_pos 3
  let expW : Fin 10 → Fin 4 := fun k ↦ match k.val with
    | 8 => 2 | 4 => 3 | _ => 0
  let fW : Fin 10 → WreathElem 4 10 := fun k ↦ WreathElem.mk (expW k) (witnessExCrd k)
  have hfW : Function.Injective fun j ↦ (fW j).coordOf := fun _ _ h ↦
    witnessExCrd_injective (by simpa only [fW, WreathElem.coordOf_mk hm] using h)
  let w := EquivariantWreathPerm.ofBaseFn hm fW hfW
  have hw_apply : ∀ k : Fin 10,
      w.1 (WreathElem.baseElem hm k) = WreathElem.mk (expW k) (witnessExCrd k) :=
    fun k ↦ ofBaseFn_apply_baseElem hm fW hfW k
  refine ⟨by rw [WreathElem.mk_lt_mk_iff hm]; decide,
    by rw [WreathElem.mk_lt_mk_iff hm]; decide, w, fun k ↦ ?_, fun heq ↦ ?_⟩
  · rw [hw_apply]; rfl
  · have h21 : WreathElem.mk (2 : Fin 4) (1 : Fin 10) ∈ EquivariantWreathPerm.pin hm w := by
      rw [heq]; simp
    rcases (EquivariantWreathPerm.mem_pin_iff hm w _).mp h21 with ⟨k, hk, hwk⟩
    have hk_val : k = 8 := by
      rw [hw_apply] at hwk
      have hcrd_eq : witnessExCrd k = 1 := (WreathElem.mk_eq_mk_iff.mp hwk).2
      fin_cases k <;> simp [witnessExCrd] at hcrd_eq; rfl
    subst hk_val
    rcases (EquivariantWreathPerm.isPeakAt_iff hm w 8).mp hk with ⟨_, _, _, hlt⟩
    change w.1 (WreathElem.baseElem hm 9) < w.1 (WreathElem.baseElem hm 8) at hlt
    rw [hw_apply, hw_apply, WreathElem.mk_lt_mk_iff hm] at hlt
    revert hlt; decide

end Witnesses

end Papers.arxiv_2510_03580
