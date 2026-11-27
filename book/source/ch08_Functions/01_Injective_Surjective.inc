.. _inj_surj:

Injectivity and surjectivity
----------------------------

.. _functions_intro:

Example
~~~~~~~

We have studied particular functions before.  For example, the Fibonacci sequence from
:numref:`Example %s <fibonacci>` is a function from :math:`\mathbb{N}` to :math:`\mathbb{Z}`: it
takes in a natural number, for example 5, and gives out an integer, in this case 8 (the index-5
term of the sequence).

.. code-block:: lean

   def F : ℕ → ℤ
     | 0 => 1
     | 1 => 1
     | n + 2 => F (n + 1) + F n

   #eval F 5 -- infoview displays `8`

The *domain* of a function is the type where it takes its input values, and the *codomain* of a
function is the type where it takes its output values.  For example, the domain of the Fibonacci
sequence is :math:`\mathbb{N}` and its codomain is :math:`\mathbb{Z}`.  The type of functions with
domain :math:`\mathbb{N}` and codomain :math:`\mathbb{Z}` is denoted
:math:`\mathbb{N}\to \mathbb{Z}`.  Lean will confirm for us that the Fibonacci sequence ``F`` has
this type:

.. code-block:: lean

   #check @F -- infoview displays `F : ℕ → ℤ`

Another way to define a function is by a closed formula.  For example,
"let :math:`q:\mathbb{R}\to \mathbb{R}` be the function defined by, :math:`q(x)=x+3`."  In Lean we
can write this as

.. code-block:: lean

   def q (x : ℝ) : ℝ := x + 3

This function has domain :math:`\mathbb{R}` and codomain :math:`\mathbb{R}` -- I even said when I
was defining it that I was making :math:`q` to have type :math:`\mathbb{R}\to \mathbb{R}`.  Let's
check that this is indeed the type of the Lean object:

.. code-block:: lean

   #check @q -- infoview displays `q : ℝ → ℝ`

A third way to define a function, if we expect to use it just once and don't want to waste a name on
it, is by using the notation :math:`\mapsto`: we can refer to "the function :math:`x \mapsto x ^ 2`
from :math:`\mathbb{R}` to :math:`\mathbb{R}`". Here is the same notation in Lean:

.. code-block:: lean

   #check fun (x : ℝ) ↦ x ^ 2 -- infoview displays `fun x ↦ x ^ 2 : ℝ → ℝ`

.. _injective_def:

Definition
~~~~~~~~~~

Now that we have the notation :math:`X\to Y` for "the type of functions from :math:`X` to
:math:`Y`", we can introduce properties of functions, in the same way that we have previously
introduced properties (like "odd" and "prime") of numbers.  Here is our first one.

.. admonition:: Definition

   A function :math:`f : X \to Y` is *injective*, if for all :math:`x_1` and :math:`x_2` of type
   :math:`X`, if :math:`f(x_1)=f(x_2)`, then :math:`x_1=x_2`.

.. code-block:: lean

   def Injective (f : X → Y) : Prop := ∀ {x1 x2 : X}, f x1 = f x2 → x1 = x2

Example
~~~~~~~

.. admonition:: Problem

   Show that the function :math:`q:\mathbb{R}\to\mathbb{R}` from
   :numref:`Example %s <functions_intro>` is injective.

.. admonition:: Solution

   Let :math:`x_1` and :math:`x_2` be real numbers and suppose that :math:`q(x_1)=q(x_2)`.  Then
   :math:`x_1+3=x_2+3`, so :math:`x_1=x_2`.

Here is this solution in Lean.  Note that after unfolding the definition "injective" using the
command ``dsimp [Injective]``, the goal state displays

.. code-block:: text

   ⊢ ∀ ⦃x1 x2 : ℝ⦄, q x1 = q x2 → x1 = x2

This is the "injective" definition specialized to the problem at hand.

.. code-block:: lean

   example : Injective q := by
     dsimp [Injective]
     intro x1 x2 h
     dsimp [q] at h
     addarith [h]

.. _not_injective_example:

Example
~~~~~~~

.. admonition:: Problem

   Show that the function :math:`x \mapsto x ^ 2` from :math:`\mathbb{R}` to :math:`\mathbb{R}`
   is not injective.

.. admonition:: Solution

   We must show that there exist real numbers :math:`x_1` and :math:`x_2`, such that
   :math:`x_1{}^2=x_2{}^2` and :math:`x_1\ne x_2`.  Indeed, -1 and 1 have these properties.

The first sentence of that proof was a negation-normalization: I unfolded the "injective" definition
and restated its negation in a logically equivalent but more convenient form.  Recall that in Lean
we do this using the tactic ``push_neg``.  Here is the goal state after the tactic ``push_neg`` has
been used:

.. code-block:: text

   ⊢ ∃ x1 x2, x1 ^ 2 = x2 ^ 2 ∧ x1 ≠ x2

And here is the full Lean proof.

.. code-block:: lean

   example : ¬ Injective (fun x : ℝ ↦ x ^ 2) := by
     dsimp [Injective]
     push_neg
     use -1, 1
     constructor
     · numbers
     · numbers

.. _surjective_def:

Definition
~~~~~~~~~~

.. admonition:: Definition

   A function :math:`f : X \to Y` is *surjective*, if for all :math:`y` of type :math:`Y`, there
   exists :math:`x` of type :math:`X`, such that :math:`f(x)=y`.

.. code-block:: lean

   def Surjective (f : X → Y) : Prop := ∀ y : Y, ∃ x : X, f x = y

Example
~~~~~~~

.. admonition:: Problem

   Consider the function :math:`s:\mathbb{Q}\to\mathbb{Q}` defined by, :math:`s(a)=3a+2`. Show that
   :math:`s` is surjective.

.. admonition:: Solution

   Let :math:`y` be a rational number.  Then

   .. math::

      s\left(\frac{y-2}{3}\right)&=3\left(\frac{y-2}{3}\right)+2\\
      &=y.

Here is the solution in Lean.  The goal state after unfolding the definition of "surjective" is

.. code-block:: text

   ⊢ ∀ (y : ℚ), ∃ x, s x = y

which confirms what we need to prove and why what we wrote in the text proof above is sufficient.

.. code-block:: lean

   def s (a : ℚ) : ℚ := 3 * a + 2

   example : Surjective s := by
     dsimp [Surjective]
     intro y
     use (y - 2) / 3
     calc s ((y - 2) / 3) = 3 * ((y - 2) / 3) + 2 := by rw [s]
       _ = y := by ring

.. _not_surjective:

Example
~~~~~~~

.. admonition:: Problem

   Show that the function :math:`x \mapsto x ^ 2` from :math:`\mathbb{R}` to :math:`\mathbb{R}`
   is not surjective.

.. admonition:: Solution

   We will show that there exists a real number :math:`y`, such that for all real numbers :math:`x`,
   :math:`x^2\ne y`.

   Indeed, let us show that -1 has this property.  Let :math:`x` be a real number.  Then

   .. math::

      -1&<0\\
      &\le x^2,

   so :math:`x^2\ne -1`.

As in :numref:`Example %s <not_injective_example>`, the first sentence constitutes a
negation-normalization of the definition of "surjective" in this context.  Effectively we are stating
what would be the goal state in the Lean proof after ``push_neg``.

.. code-block:: text

   ⊢ ∃ y, ∀ (x : ℝ), x ^ 2 ≠ y

And here is the full Lean proof.

.. code-block:: lean

   example : ¬ Surjective (fun x : ℝ ↦ x ^ 2) := by
     dsimp [Surjective]
     push_neg
     use -1
     intro x
     apply ne_of_gt
     calc -1 < 0 := by numbers
       _ ≤ x ^ 2 := by extra

.. _musketeer:

Example
~~~~~~~

We have so far seen numeric types, like the integers :math:`\mathbb{Z}` and the real numbers
:math:`\mathbb{R}`, and function types, like :math:`\mathbb{Z}\to \mathbb{R}` (the functions from
:math:`\mathbb{Z}` to :math:`\mathbb{R}`).

Another way to make a type is as a finite set of options.  Finite types are useful for conceptual
examples, because everything is explicit and checkable.

.. code-block:: lean

   inductive Musketeer
     | athos
     | porthos
     | aramis
     deriving DecidableEq

Here is how to define a function whose domain is a given finite inductive type.

.. code-block:: lean

   def f : Musketeer → Musketeer
     | athos => aramis
     | porthos => aramis
     | aramis => athos

.. admonition:: Problem

   Show that the function :math:`f` is not injective.

.. figure:: /_static/musketeer1a.png

.. code-block:: lean

   example : ¬ Injective f := by
     dsimp [Injective]
     push_neg
     use athos, porthos
     dsimp [f] -- optional
     exhaust

The tactic ``exhaust`` is new here.  At the place where it is used, the goal state is

.. code-block:: text

   aramis = aramis ∧ athos ≠ porthos

that is,

.. code-block:: text

   True ∧ ¬ False

which is logically equivalent to ``True``.  The tactic ``exhaust`` can do this kind of propositional
logic reasoning, up to arbitrary complexity.

In particular, ``exhaust`` can prove any (true) variable-free statement in an inductive type, and
that's how we'll use it in this chapter.  We start making more serious use of ``exhaust`` in
:numref:`Chapter %s <sets>`.

Example
~~~~~~~

.. admonition:: Problem

   Show that the function :math:`f` defined in :numref:`Example %s <musketeer>` is not surjective.

.. figure:: /_static/musketeer1b.png

We can case-check on a variable ``a`` in a finite inductive type using the tactic ``cases``.

.. code-block:: lean

   example : ¬ Surjective f := by
     dsimp [Surjective]
     push_neg
     use porthos
     intro a
     cases a
     · exhaust
     · exhaust
     · exhaust

Such proofs can become repetitive, and you may wish to use a trick we have seen before (for example
:numref:`Example %s <prime_test>`, :numref:`Example %s <better_prime_test>`,
:numref:`Example %s <mod_add_div>`, :numref:`Example %s <gcd_nonneg>`): when a tactic such as
``cases`` generates many goals which can all be proved by the same tactic, you can write
``<;>`` to apply the tactic to all those goals.

.. code-block:: lean

   -- better (more automated) version of the previous proof
   example : ¬ Surjective f := by
     dsimp [Surjective]
     push_neg
     use porthos
     intro a
     cases a <;> exhaust

You might also like to check that the ``cases a <;> exhaust`` line is necessary; ``exhaust`` can't close
the goal on its own.  As discussed in :numref:`Example %s <musketeer>`, ``exhaust`` can prove any
(true) *variable-free* statement in an inductive type, but before the ``cases a <;> exhaust`` line the
goal state is

.. code-block:: text

   a : Musketeer
   ⊢ f a ≠ porthos

which contains a variable, ``a``.

.. _musketeer2:

Example
~~~~~~~

Let :math:`g` be the following function from the Musketeer type to itself:

.. code-block:: lean

   def g : Musketeer → Musketeer
     | athos => porthos
     | porthos => aramis
     | aramis => athos

.. figure:: /_static/musketeer2.png

.. admonition:: Problem

   Show that the function :math:`g` is injective.

There are a lot of cases in this proof -- :math:`3 \times 3 = 9`, to be precise.  Fortunately
``exhaust`` can prove all of them!

.. code-block:: lean

   example : Injective g := by
     dsimp [Injective]
     intro x1 x2 hx
     cases x1 <;> cases x2 <;> exhaust

Example
~~~~~~~

.. admonition:: Problem

   Show that the function :math:`g` defined in :numref:`Example %s <musketeer2>` is surjective.

.. code-block:: lean

   example : Surjective g := by
     dsimp [Surjective]
     intro y
     cases y
     · use aramis
       exhaust
     · use athos
       exhaust
     · use porthos
       exhaust

Example
~~~~~~~

We finish with a relatively hard example.  The proof here is efficient and self-contained but not
particularly well-motivated.  For an alternative (perhaps more intuitive) approach, combine the second to last
exercise in this section (the one about *strictly monotone* functions) with the idea from
:numref:`Example %s <cube_inequality>`.

.. admonition:: Problem

   Show that the function :math:`x \mapsto x ^ 3` from :math:`\mathbb{R}` to :math:`\mathbb{R}` is
   injective.

.. admonition:: Solution

   Let :math:`x_1` and :math:`x_2` be real numbers and suppose that :math:`x_1{}^3=x_2{}^3`.  Then

   .. math::

      (x_1-x_2)(x_1{}^2+x_1x_2+x_2{}^2)&=x_1{}^3-x_2{}^3\\
        &=x_1{}^3-x_1{}^3\\
        &=0,

   so either :math:`x_1-x_2=0`, in which case we are done, or :math:`x_1{}^2+x_1x_2+x_2{}^2=0`, which
   we henceforth assume.

   We now consider a further case split according to whether :math:`x_1=0`.

   **Case 1** (:math:`x_1=0`): Then

   .. math::

      x_2{}^3&=x_1{}^3\\
        &=0^3\\&=0,

   so :math:`x_2=0` also.  Thus :math:`x_1=0=x_2` as required.

   **Case 2** (:math:`x_1\ne 0`): Then

   .. math::

      0&< x_1{}^2+\left((x_1+x_2)^2+x_2{}^2\right)\\
      &=2(x_1{}^2+x_1x_2+x_2{}^2)\\
      &=2\cdot 0\\
      &=0,

   contradiction.

.. code-block:: lean

   example : Injective (fun (x:ℝ) ↦ x ^ 3) := by
     intro x1 x2 hx
     dsimp at hx
     have H : (x1 - x2) * (x1 ^ 2 + x1 * x2 + x2 ^ 2) = 0
     · calc (x1 - x2) * (x1 ^ 2 + x1 * x2 + x2 ^ 2) = x1 ^ 3 - x2 ^ 3 := by ring
         _ = x1 ^ 3 - x1 ^ 3 := by rw [hx]
         _ = 0 := by ring
     rw [mul_eq_zero] at H
     obtain H1 | H2 := H
     · -- case 1: x1 - x2 = 0
       addarith [H1]
     · -- case 2: x1 ^2 + x1 * x2 + x2 ^ 2  = 0
       by_cases hx1 : x1 = 0
       · -- case 2a: x1 = 0
         have hx2 :=
         calc x2 ^ 3 = x1 ^ 3 := by rw [hx]
           _ = 0 ^ 3 := by rw [hx1]
           _ = 0 := by numbers
         cancel 3 at hx2
         calc x1 = 0 := by rw [hx1]
           _ = x2 := by rw [hx2]
       · -- case 2b: x1 ≠ 0
         have :=
         calc 0 < x1 ^ 2 + ((x1 + x2) ^ 2 + x2 ^ 2) := by extra
             _ = 2 * (x1 ^ 2 + x1 * x2 + x2 ^ 2) := by ring
             _ = 2 * 0 := by rw [H2]
             _ = 0 := by ring
         numbers at this -- contradiction!

Exercises
~~~~~~~~~

1. Prove or disprove that the function :math:`x \mapsto x-12` from :math:`\mathbb{Q}` to
   :math:`\mathbb{Q}` is injective.

   (If you think it's true, prove it, by solving the first version below.  If you think it's false,
   solve the second version.)

   .. code-block:: lean

      example : Injective (fun (x : ℚ) ↦ x - 12) := by
        sorry

      example : ¬ Injective (fun (x : ℚ) ↦ x - 12) := by
        sorry

2. Prove or disprove that the function :math:`x \mapsto 3` from :math:`\mathbb{R}` to
   :math:`\mathbb{R}` is injective.

   (If you think it's true, prove it, by solving the first version below.  If you think it's false,
   solve the second version.)

   .. code-block:: lean

      example : Injective (fun (x : ℝ) ↦ 3) := by
        sorry

      example : ¬ Injective (fun (x : ℝ) ↦ 3) := by
        sorry

3. Prove or disprove that the function :math:`x \mapsto 3x-1` from :math:`\mathbb{Q}` to
   :math:`\mathbb{Q}` is injective.

   (If you think it's true, prove it, by solving the first version below.  If you think it's false,
   solve the second version.)

   .. code-block:: lean

      example : Injective (fun (x : ℚ) ↦ 3 * x - 1) := by
        sorry

      example : ¬ Injective (fun (x : ℚ) ↦ 3 * x - 1) := by
        sorry

4. Prove or disprove that the function :math:`x \mapsto 3x-1` from :math:`\mathbb{Z}` to
   :math:`\mathbb{Z}` is injective.

   (If you think it's true, prove it, by solving the first version below.  If you think it's false,
   solve the second version.)

   .. code-block:: lean

      example : Injective (fun (x : ℤ) ↦ 3 * x - 1) := by
        sorry

      example : ¬ Injective (fun (x : ℤ) ↦ 3 * x - 1) := by
        sorry

5. Prove or disprove that the function :math:`x \mapsto 2x` from :math:`\mathbb{R}` to
   :math:`\mathbb{R}` is surjective.

   (If you think it's true, prove it, by solving the first version below.  If you think it's false,
   solve the second version.)

   .. code-block:: lean

      example : Surjective (fun (x : ℝ) ↦ 2 * x) := by
        sorry

      example : ¬ Surjective (fun (x : ℝ) ↦ 2 * x) := by
        sorry

6. Prove or disprove that the function :math:`x \mapsto 2x` from :math:`\mathbb{Z}` to
   :math:`\mathbb{Z}` is surjective.

   (If you think it's true, prove it, by solving the first version below.  If you think it's false,
   solve the second version.)

   .. code-block:: lean

      example : Surjective (fun (x : ℤ) ↦ 2 * x) := by
        sorry

      example : ¬ Surjective (fun (x : ℤ) ↦ 2 * x) := by
        sorry

7. Prove or disprove that the function :math:`n \mapsto n^2` from :math:`\mathbb{N}` to
   :math:`\mathbb{N}` is surjective.

   (If you think it's true, prove it, by solving the first version below.  If you think it's false,
   solve the second version.)

   .. code-block:: lean

      example : Surjective (fun (n : ℕ) ↦ n ^ 2) := by
        sorry

      example : ¬ Surjective (fun (n : ℕ) ↦ n ^ 2) := by
        sorry

8. Consider the following finite inductive type White, and the following function :math:`h` from
   the Musketeer type (see :numref:`Example %s <musketeer>`) to the White type. Prove or disprove
   that the function :math:`h` is injective.

   (If you think it's true, prove it, by solving the first version below.  If you think it's false,
   solve the second version.)

   .. code-block:: lean

      inductive White
        | meg
        | jack
        deriving DecidableEq

      open White

      def h : Musketeer → White
        | athos => jack
        | porthos => meg
        | aramis => jack

      example : Injective h := by
        sorry

      example : ¬ Injective h := by
        sorry

9. Prove or disprove that the function :math:`h` from the previous example is surjective.

   (If you think it's true, prove it, by solving the first version below.  If you think it's false,
   solve the second version.)

   .. code-block:: lean

      example : Surjective h := by
        sorry

      example : ¬ Surjective h := by
        sorry

10. Consider the following function :math:`l` from the White type (see the previous two problems)
    to the Musketeer type (see :numref:`Example %s <musketeer>`). Prove or
    disprove that the function :math:`l` is injective.

    (If you think it's true, prove it, by solving the first version below.  If you think it's false,
    solve the second version.)

    .. code-block:: lean

       def l : White → Musketeer
         | meg => aramis
         | jack => porthos

       example : Injective l := by
         sorry

       example : ¬ Injective l := by
         sorry

11. Prove or disprove that the function :math:`l` from the previous example is surjective.

    (If you think it's true, prove it, by solving the first version below.  If you think it's false,
    solve the second version.)

    .. code-block:: lean

       example : Surjective l := by
         sorry

       example : ¬ Surjective l := by
         sorry

12. Let :math:`f : X \to Y` be a function.  Show that :math:`f` is injective if and only if for all
    :math:`x_1` and :math:`x_2` of type :math:`X`, if :math:`x_1\ne x_2`  then
    :math:`f(x_1)\ne f(x_2)`.

    You will need to use a tactic (such as ``push_neg`` or ``by_cases``) which is capable of
    handling the subtler negations.

    .. code-block:: lean

       example (f : X → Y) : Injective f ↔ ∀ x1 x2 : X, x1 ≠ x2 → f x1 ≠ f x2 := by
         sorry

13. Prove or disprove that for all functions :math:`f:\mathbb{Q}\to \mathbb{Q}`, if :math:`f` is
    injective, then the function :math:`x \mapsto f(x)+1` from :math:`\mathbb{Q}` to
    :math:`\mathbb{Q}` is also injective.

    .. code-block:: lean

       example : ∀ (f : ℚ → ℚ), Injective f → Injective (fun x ↦ f x + 1) := by
         sorry

       example : ¬ ∀ (f : ℚ → ℚ), Injective f → Injective (fun x ↦ f x + 1) := by
         sorry

14. Prove or disprove that for all functions :math:`f:\mathbb{Q}\to \mathbb{Q}`, if :math:`f` is
    injective, then the function :math:`x \mapsto f(x)+x` from :math:`\mathbb{Q}` to
    :math:`\mathbb{Q}` is also injective.

    .. code-block:: lean

       example : ∀ (f : ℚ → ℚ), Injective f → Injective (fun x ↦ f x + x) := by
         sorry

       example : ¬ ∀ (f : ℚ → ℚ), Injective f → Injective (fun x ↦ f x + x) := by
         sorry

15. Prove or disprove that for all functions :math:`f:\mathbb{Z}\to \mathbb{Z}`, if :math:`f` is
    surjective, then the function :math:`x \mapsto 2f(x)` from :math:`\mathbb{Z}` to
    :math:`\mathbb{Z}` is also surjective.

    .. code-block:: lean

       example : ∀ (f : ℤ → ℤ), Surjective f → Surjective (fun x ↦ 2 * f x) := by
         sorry

       example : ¬ ∀ (f : ℤ → ℤ), Surjective f → Surjective (fun x ↦ 2 * f x) := by
         sorry

16. Prove or disprove that for all real numbers :math:`c`, the function :math:`x\mapsto cx` from
    :math:`\mathbb{R}` to :math:`\mathbb{R}` is surjective.

    .. code-block:: lean

       example : ∀ c : ℝ, Surjective (fun x ↦ c * x) := by
         sorry

       example : ¬ ∀ c : ℝ, Surjective (fun x ↦ c * x) := by
         sorry

17. Let :math:`f:\mathbb{Q}\to\mathbb{Q}` be a function which is *strictly monotone*; that is, for
    all rational numbers :math:`x` and :math:`y` with :math:`x<y`, it is true that :math:`f(x)<f(y)`.
    Prove that :math:`f` is injective.

    You may wish to use the lemma ``lt_trichotomy``

    .. code-block:: lean

       lemma lt_trichotomy (x y : ℚ) : x < y ∨ x = y ∨ y < x :=

    which gives a case division on the relative sizes of two rational numbers.

    .. code-block:: lean

       example {f : ℚ → ℚ} (hf : ∀ x y, x < y → f x < f y) : Injective f := by
         sorry

18. Let :math:`f:X\to\mathbb{N}` be a function, let :math:`x_0` be of type :math:`X` with
    :math:`f(x_0)=0`, and let :math:`i:X\to X` be a function such that, for all :math:`x`,
    :math:`f(i(x))=f(x)+1`.  Show that :math:`f` is surjective.  I recommend induction.

    We record this theorem for future use under the name ``surjective_of_intertwining``.

    .. code-block:: lean

       example {f : X → ℕ} {x0 : X} (h0 : f x0 = 0) {i : X → X}
           (hi : ∀ x, f (i x) = f x + 1) : Surjective f := by
         sorry
