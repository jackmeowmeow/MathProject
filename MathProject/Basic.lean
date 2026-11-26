import Mathlib

set_option linter.style.header false

/-!
# Filter products over "almost every" index

`Filter.Product F E` is the quotient of the *total* dependent functions `(i : α) → E i`
by the relation "equal on a set of indices in `F`". If even one fibre `E i` is empty,
there are no total functions at all, so the product is empty, even when the empty
fibres form a set that `F` ignores.

This file shows the problem on an example and then builds a version whose
representatives only need to be defined on some set in `F`.

## The problem

Mathlib's relation (`Filter.productSetoid`, a dependent version of `Filter.germSetoid`):

```
def productSetoid (l : Filter α) (ε : α → Type*) : Setoid ((a : _) → ε a) where
  r f g := ∀ᶠ a in l, f a = g a
```

The relation itself only looks at "almost every" index, but its representatives must be
defined at *every* index.

## The fix

Take as representatives the pairs `(D, f)` with `D ∈ F` and `f ∈ ∏_{i ∈ D} E i`, and set

  `(D, f) ∼_F (D', g)  ↔  {i ∈ D ∩ D' | f i = g i} ∈ F`.

Why this case is often ignored:
https://mathoverflow.net/questions/55989/ultraproducts-and-the-empty-set

## Ultrapowers

For an ultrafilter `U` on an index set `I`, the ultrapower `Ultra U α` is the partial product
with constant fibre `α`. It is defined for every ultrafilter; it is a proper (nonstandard)
extension of `α` when `U` is free, i.e. contains the Fréchet filter of cofinite sets.
The index set `ℕ` serves as a test case: there `big U = [n ↦ n]` exceeds every standard
natural number.

## A related proposal from Zulip

```
instance : CoeSort (Filter α) (Type _) where coe f := f.sets
instance (f : Filter α) : CoeSort f (Type _) where coe s := s

def Filter.betterProductSetoid (l : Filter α) (ε : α → Type*) :
    Setoid ((s : l) × ((a : s) → ε a)) where
  r := fun ⟨s, f⟩ ⟨t, g⟩ => ∃ (u : l) (hs : u ≤ s) (ht : u ≤ t),
    ∀ x : u, f ⟨x, hs x.prop⟩ = g ⟨x, ht x.prop⟩
  iseqv := sorry

def Filter.betterProduct (l : Filter α) (ε : α → Type*) :=
  Quotient <| l.betterProductSetoid ε
```
-/

open Set Filter

namespace Product

/-! ## Example: one empty fibre empties Mathlib's product -/

/-- The fibre over `i` is `{0, 1, …, i - 1}`, so the fibre over `0` is empty. -/
def A (i : ℕ) := Finset.range i

/-- The fibre over `0` is empty. -/
theorem zero_fiber_is_empty : IsEmpty (A 0) :=
  ⟨fun n => List.not_mem_nil n.property⟩

/-- Whatever the filter (even one that ignores the index `0`), Mathlib's product of
the fibres `A i` is empty: a representative would need a value in `A 0`. -/
theorem mathlib_product_empty (F : Filter ℕ) :
    IsEmpty (Filter.Product F (fun i => (A i : Type))) := by
  constructor
  intro x
  unfold Filter.Product at x
  exact Quotient.inductionOn x (fun f => zero_fiber_is_empty.false (f 0))

/-! ## The partial product: representatives defined almost everywhere -/

variable {α : Type*} (F : Filter α) (E : α → Type*)

/-- A partial section of `E`: a choice of an element of `E i` for every index `i` in a
domain that belongs to `F`. -/
structure Section where
  /-- The indices where the section is defined. -/
  domain : Set α
  /-- The domain is large, i.e. it belongs to `F`. -/
  large : domain ∈ F
  /-- The value at each index of the domain. -/
  value : (i : domain) → E i.val

/-- Two sections are equivalent when, for `F`-almost every index, they agree wherever
both are defined. -/
def partialProductSetoid : Setoid (Section F E) where
  r f g := ∀ᶠ i in F, ∀ (hf : i ∈ f.domain) (hg : i ∈ g.domain),
    f.value ⟨i, hf⟩ = g.value ⟨i, hg⟩
  iseqv := by
    refine ⟨?_, ?_, ?_⟩
    · -- reflexive
      intro f
      exact Filter.Eventually.of_forall (fun _ _ _ => rfl)
    · -- symmetric
      intro f g h
      exact h.mono (fun _ hi hf hg => (hi hg hf).symm)
    · -- transitive: on the domain of `g`, which is large, chain the two equalities
      intro f g u hfg hgu
      filter_upwards [hfg, hgu, g.large] with i hi hj ht
      intro hf hu
      exact (hi hf ht).trans (hj ht hu)

/-- The partial filter product: sections on large sets, up to `partialProductSetoid`. -/
def PartialProduct := Quotient (partialProductSetoid F E)

end Product

noncomputable section

/-- The ultrapower of `α` along an ultrafilter `U` on an index set `I`: the partial product
whose fibre is `α` at every index (the constant family `fun _ ↦ α`). For example, for a free
ultrafilter `U` on `ℕ`, `Ultra U ℕ` contains nonstandard natural numbers. -/
def Ultra {I : Type} (U : Ultrafilter I) (α : Type) : Type :=
  Product.PartialProduct (U : Filter I) (fun _ ↦ α)

namespace Ultra

variable {I : Type} {U : Ultrafilter I}

/-- The equivalence class `[s]` of a section `s`, where two sections are equivalent when,
for `U`-almost every index, they agree wherever both are defined. Every element of
`Ultra U α` is of this form. -/
def mk {α : Type} (s : Product.Section (U : Filter I) (fun _ ↦ α)) : Ultra U α :=
  Quotient.mk (Product.partialProductSetoid (U : Filter I) (fun _ ↦ α)) s

/-- The class `[f]` of a total function `f : I → α`, viewed as a section with domain `I`. -/
def ofFun {α : Type} (f : I → α) : Ultra U α :=
  mk ⟨univ, univ_mem, fun i ↦ f i⟩

/-- Two total functions give the same element of the ultrapower exactly when they agree for
`U`-almost every index: `[f] = [g] ↔ f =ᶠ[U] g`. -/
theorem ofFun_eq_ofFun {α : Type} {f g : I → α} :
    ofFun (U := U) f = ofFun g ↔ f =ᶠ[(U : Filter I)] g :=
  ⟨fun h ↦ (Quotient.exact h).mono fun _ hi ↦ hi trivial trivial,
    fun h ↦ Quotient.sound (h.mono fun _ hi _ _ ↦ hi)⟩

/-- The standard embedding `α → Ultra U α`: `a` is sent to the class of the constant
function with value `a`. -/
@[coe] def lift {α : Type} (a : α) : Ultra U α := ofFun (fun _ ↦ a)
instance {I : Type} (U : Ultrafilter I) (α : Type) : Coe α (Ultra U α) := ⟨Ultra.lift⟩

/-- The standard embedding is injective: if `lift a₁ = lift a₂`, then `a₁ = a₂` holds on a
set in `U`; this set is nonempty, hence `a₁ = a₂`. -/
theorem lift.inj {α : Type} : (Ultra.lift (U := U) (α := α)).Injective := by
  intro a₁ a₂ eq
  have h : ∀ᶠ i in (U : Filter I), ∀ (_ : i ∈ univ) (_ : i ∈ univ), a₁ = a₂ :=
    Quotient.exact eq
  obtain ⟨i, hi⟩ := h.exists
  exact hi trivial trivial

/-- If `α` is finite, the standard embedding is surjective: the domain of a section is the
finite union of the sets on which it takes each value, and an ultrafilter containing a
finite union contains one of its members. -/
theorem lift.surj {α : Type} [Finite α] : (lift (U := U) (α := α)).Surjective := by
  intro x
  induction x using Quotient.inductionOn with | h s => ?_
  -- S a: the indices where the section is defined and takes the value `a`
  let S : α → Set I := fun a ↦ {i | ∃ h : i ∈ s.domain, s.value ⟨i, h⟩ = a}
  -- the finitely many sets `S a` cover the domain, so the ultrafilter contains one of them
  have hcover : (⋃ a ∈ (univ : Set α), S a) ∈ U := by
    apply Filter.mem_of_superset s.large
    intro i hi
    simp only [mem_iUnion]
    exact ⟨s.value ⟨i, hi⟩, trivial, hi, rfl⟩
  obtain ⟨a, -, ha⟩ := (Ultrafilter.finite_biUnion_mem_iff finite_univ).mp hcover
  refine ⟨a, Quotient.sound ?_⟩
  show ∀ᶠ i in (U : Filter I), ∀ (_ : i ∈ univ) (h : i ∈ s.domain),
    a = s.value ⟨i, h⟩
  filter_upwards [ha] with i ⟨h, hv⟩
  intro _ _
  exact hv.symm

/-- For finite `α`, the standard embedding is a bijection `α ≃ Ultra U α`. -/
def liftFin {α : Type} [Finite α] : α ≃ Ultra U α :=
  .ofBijective Ultra.lift ⟨Ultra.lift.inj, Ultra.lift.surj⟩
/-- For finite `α`, the standard part of `a : Ultra U α`: the unique `b : α` with
`lift b = a`. -/
def std {α : Type} [Finite α] (a : Ultra U α) : α := liftFin.symm a

/-- Application of a nonstandard function to a nonstandard element, index by index. The
result is defined on the intersection of the two domains, which belongs to `U` because
filters are closed under finite intersections. -/
def app {α : Type} {β : Type} (f : Ultra U (α → β)) (a : Ultra U α) : Ultra U β :=
  Quotient.lift₂
    (fun f' a' ↦ mk ⟨f'.domain ∩ a'.domain, inter_mem f'.large a'.large,
      fun i ↦ f'.value ⟨i, i.2.1⟩ (a'.value ⟨i, i.2.2⟩)⟩)
    (by
      intro f₁ a₁ f₂ a₂ hf ha
      apply Quotient.sound
      show ∀ᶠ i in (U : Filter I), _
      filter_upwards [hf, ha] with i h₁ h₂
      intro p q
      simp only [h₁ p.1 q.1, h₂ p.2 q.2])
    f a

/-- Extensionality: a nonstandard function is determined by its values. If `f₁ ≠ f₂`, they
differ on a set `T ∈ U`, and an element defined only on `T` separates them. This is
needed for the `FunLike` instance below. -/
theorem app.inj {α β : Type} (f₁ f₂ : Ultra U (α → β)) (eq : app f₁ = app f₂) : f₁ = f₂ := by
  induction f₁ using Quotient.inductionOn with | h s₁ => ?_
  induction f₂ using Quotient.inductionOn with | h s₂ => ?_
  apply Quotient.sound
  show ∀ᶠ i in (U : Filter I), ∀ (h₁ : i ∈ s₁.domain) (h₂ : i ∈ s₂.domain),
    s₁.value ⟨i, h₁⟩ = s₂.value ⟨i, h₂⟩
  by_contra hne
  -- T: the indices where both are defined and some point `x` tells them apart
  have hT : {i | ∃ (h₁ : i ∈ s₁.domain) (h₂ : i ∈ s₂.domain) (x : α),
      s₁.value ⟨i, h₁⟩ x ≠ s₂.value ⟨i, h₂⟩ x} ∈ (U : Filter I) := by
    have hc := Ultrafilter.compl_mem_iff_notMem.mpr hne
    filter_upwards [hc] with i hi
    simp only [mem_compl_iff, mem_ofPred_eq, not_forall] at hi
    obtain ⟨h₁, h₂, hne'⟩ := hi
    exact ⟨h₁, h₂, Function.ne_iff.mp hne'⟩
  -- the witness: defined only on T, picks such a point at each index
  let a : Ultra U α := mk ⟨_, hT, fun i ↦ i.2.choose_spec.choose_spec.choose⟩
  have h : ∀ᶠ i in (U : Filter I), _ := Quotient.exact (congrFun eq a)
  obtain ⟨i, hi, hTi⟩ := (h.and hT).exists
  exact hTi.choose_spec.choose_spec.choose_spec
    (hi ⟨hTi.choose, hTi⟩ ⟨hTi.choose_spec.choose, hTi⟩)

-- Elements of `Ultra U (α → β)` can be applied as functions `Ultra U α → Ultra U β`.
instance {I : Type} (U : Ultrafilter I) (α β : Type) :
    FunLike (Ultra U (α → β)) (Ultra U α) (Ultra U β) where
  coe := app
  coe_injective := app.inj

/-- The diagonal `[i ↦ i]`: the class of the identity of `I`, an element of `Ultra U I`. -/
def diag (U : Ultrafilter I) : Ultra U I := ofFun id

/-- For a free ultrafilter the diagonal is nonstandard: it agrees with `lift i` only on
`{i}`, and a free ultrafilter contains no finite set. -/
theorem diag_ne_lift (hU : (U : Filter I) ≤ .cofinite) (i : I) : diag U ≠ lift i := by
  intro eq
  have h : ∀ᶠ j in (U : Filter I), ∀ (_ : j ∈ univ) (_ : j ∈ univ), j = i :=
    Quotient.exact eq
  obtain ⟨j, hj, hne⟩ := (h.and (hU (Filter.eventually_cofinite_ne i))).exists
  exact hne (hj trivial trivial)

end Ultra

-- Order on `Ultra U α`: `a < b` holds when `a i < b i` for `U`-almost every index `i`.
instance {I : Type} (U : Ultrafilter I) (α : Type) [LT α] : LT (Ultra U α) where
  lt a b := (Ultra.lift LT.lt a b).std

/-! ## Test case: the index set `ℕ` -/

section NatTest

variable (U : Ultrafilter ℕ)

/-- Inside this section, `∗α` means `Ultra U α` for the fixed ultrafilter `U`. -/
local notation "∗" α:max => Ultra U α

/-- Inside this section, `* s` means the class `[s]` of a section `s` in `∗α`. -/
local notation "*" a => Ultra.mk a

/-- Inside this section, `⟦f⟧ᵤ` means the class `[f]` of a function `f : ℕ → α` in `∗α`. -/
local notation "⟦" f "⟧ᵤ" => Ultra.ofFun (U := U) f

/-- The diagonal `[n ↦ n]` for the index set `ℕ`; nonstandard when `U` is free. -/
def big : ∗ℕ := Ultra.diag U

/-- `big U` is the class of the identity. -/
example : big U = ⟦id⟧ᵤ := rfl

/-- `big` is non-standard, as a case of the general `diag_ne_lift`. -/
example (hU : (U : Filter ℕ) ≤ .cofinite) (n : ℕ) : big U ≠ (n : ∗ℕ) :=
  Ultra.diag_ne_lift hU n

/-- Applying a nonstandard function to a nonstandard number. -/
example (f : ∗(ℕ → ℕ)) (x : ∗ℕ) : ∗ℕ := f x

/-- For a free ultrafilter `U`, `big U` is greater than every standard natural number. -/
theorem big_gt (hU : (U : Filter ℕ) ≤ .cofinite) (n : ℕ) : (n : ∗ℕ) < big U := by
  -- `U` refines the Fréchet filter, so it contains every cofinite set,
  -- in particular `{i | n < i}`, whose complement `{i | i ≤ n}` is finite
  have hev : ∀ᶠ i in (U : Filter ℕ), n < i :=
    hU (Filter.eventually_cofinite.mpr
      ((Set.finite_le_nat n).subset fun _ hi ↦ not_lt.mp hi))
  -- so the comparison `n < big` is true on a set in the ultrafilter
  have hx : Ultra.app (Ultra.app (Ultra.lift (U := U) (LT.lt : ℕ → ℕ → Prop))
      (Ultra.lift n)) (big U) = Ultra.lift True := by
    apply Quotient.sound
    show ∀ᶠ i in (U : Filter ℕ), _
    filter_upwards [hev] with i hi
    intro _ _
    simpa using hi
  have hstd : Ultra.std (Ultra.lift (U := U) True) = True :=
    Ultra.liftFin.symm_apply_apply True
  change Ultra.std (Ultra.app (Ultra.app (Ultra.lift (U := U) (LT.lt : ℕ → ℕ → Prop))
    (Ultra.lift n)) (big U))
  rw [hx, hstd]
  trivial

end NatTest

/-- Example: Mathlib's free ultrafilter `hyperfilter ℕ` (built from the Fréchet filter). -/
example (n : ℕ) : (n : Ultra (hyperfilter ℕ) ℕ) < big (hyperfilter ℕ) :=
  big_gt (hyperfilter ℕ) hyperfilter_le_cofinite n

end
