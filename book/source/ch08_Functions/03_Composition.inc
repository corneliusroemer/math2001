.. _composition:

Composition of functions
------------------------

Definition
~~~~~~~~~~

.. admonition:: Definition

   The *composition* of the function :math:`g : Y \to Z` with the function :math:`f : X \to Y` is the
   function from :math:`X` to :math:`Z` which sends :math:`x` to :math:`g(f(x))`.

.. code-block:: lean

   def comp (f : X → Y) (g : Y → Z) (x : X) : Z := g (f x)

The composition of :math:`g : Y \to Z` with :math:`f : X \to Y` is denoted :math:`g \circ f` (in
Lean, ``g ∘ f``).

.. _ext:

Example
~~~~~~~

.. admonition:: Problem

   Let :math:`f:\mathbb{R}\to\mathbb{R}` be the function defined by, :math:`f(a)=a+3`.
   Let :math:`g:\mathbb{R}\to\mathbb{R}` be the function defined by, :math:`g(b)=2b`.
   Let :math:`h:\mathbb{R}\to\mathbb{R}` be the function defined by, :math:`h(c)=2c+6`.

   Show that :math:`g \circ f = h`.

.. admonition:: Solution

   Let :math:`x` be a real number.  Then

   .. math::

      (g \circ f) (x)&=g(f(x))\\
      &=2(x+3)\\
      &=2x+6\\
      &=h(x).

In the Lean proof, note the new tactic ``ext``.  To prove two functions are equal, we have to
show that they are equal on every input.  This is what the tactic ``ext`` does.  (The name stands
for "extensionality".) Before we use it, the goal state is

.. code-block:: text

   ⊢ g ∘ f = h

After we use it, the goal state is

.. code-block:: text

   x : ℝ
   ⊢ (g ∘ f) x = h x

Here is the full Lean proof.

.. code-block:: lean

   def f (a : ℝ) : ℝ := a + 3
   def g (b : ℝ) : ℝ := 2 * b
   def h (c : ℝ) : ℝ := 2 * c + 6

   example : g ∘ f = h := by
     ext x
     calc (g ∘ f) x = g (f x) := by rfl
       _ = 2 * (x + 3) := by rfl
       _ = 2 * x + 6 := by ring
       _ = h x := by rfl

Definition
~~~~~~~~~~

.. admonition:: Definition

   The *identity function* :math:`\operatorname{Id}_X:X\to X` is the function which sends each
   :math:`x` of type :math:`X` to itself.

.. code-block:: lean

   def id (x : X) : X := x

Example
~~~~~~~

.. admonition:: Problem

   Let :math:`s:\mathbb{R}\to\mathbb{R}` be the function defined by, :math:`s(x)=5-x`.

   Show that :math:`s \circ s = \operatorname{Id}_\mathbb{R}`.

.. admonition:: Solution

   Let :math:`x` be a real number.  We must show that :math:`5 - (5 - x) = x`, which is true.

.. code-block:: lean

   def s (x : ℝ) : ℝ := 5 - x

   example : s ∘ s = id := by
     ext x
     dsimp [s]
     ring

Definition
~~~~~~~~~~

.. admonition:: Definition

   A function :math:`g : Y \to X` is an *inverse* of :math:`f : X \to Y`, if
   :math:`g \circ f=\operatorname{Id}_X` and :math:`f \circ g=\operatorname{Id}_Y`.

.. code-block:: lean

   def Inverse (f : X → Y) (g : Y → X) : Prop := g ∘ f = id ∧ f ∘ g = id

.. _humour:

Example
~~~~~~~

Consider the following finite inductive type Humour:

.. code-block:: lean

   inductive Humour
     | melancholic
     | choleric
     | phlegmatic
     | sanguine
     deriving DecidableEq

Consider the following function :math:`p` from the Humour type to itself.

.. code-block:: lean

   def p : Humour → Humour
     | melancholic => choleric
     | choleric => sanguine
     | phlegmatic => phlegmatic
     | sanguine => melancholic

.. figure:: /_static/humour.png

.. admonition:: Problem

   Define a function :math:`q` from the Humour type to itself which is inverse to :math:`p`, and
   prove this.

.. code-block:: lean

   def q : Humour → Humour
     | melancholic => sanguine
     | choleric => melancholic
     | phlegmatic => phlegmatic
     | sanguine => choleric

   example : Inverse p q := by
     constructor
     · ext x
       cases x <;> exhaust
     · ext x
       cases x <;> exhaust

.. _bijective_to_inverse:

Example
~~~~~~~

.. admonition:: Proposition

   Let :math:`f : X \to Y` be a bijective function.  Then there exists a function
   :math:`g : Y \to X` which is inverse to :math:`f`.

.. admonition:: Proof

   Define a function :math:`g : Y \to X` as follows: given :math:`y` of type :math:`Y`, by the
   surjectivity of :math:`f` there exists an :math:`x` of type :math:`X` such that :math:`f(x)=y`,
   and we set :math:`g(y)` to be this :math:`x`.  Thus, for all :math:`y`, it is true that
   :math:`f(g(y))=y`. (:math:`\star`)

   This immediately shows that :math:`f \circ g = \operatorname{Id}_Y`.  To show that
   :math:`g \circ f = \operatorname{Id}_X`, let :math:`x` be of type :math:`X`.  We have, by
   (:math:`\star`), that

   .. math::

      f((g \circ f)(x))&=f(g(f(x)))\\
      &=f(x)\\
      &=f(\operatorname{Id}_X(x)),

   so by the injectivity of :math:`f`, it follows that
   :math:`(g \circ f)(x) = \operatorname{Id}_X(x)`.

To write this proof in Lean, we need a tactic, ``choose``, [#]_ which is not used elsewhere in the
book. This tactic constructs the function :math:`g : Y \to X`
as described in the first paragraph of the text proof.  More precisely, given the hypothesis

.. code-block:: text

   h_surj: ∀ (b : Y), ∃ a, f a = b

the tactic invocation ``choose g hg using h_surj`` creates a function consisting of a "choice" of
the ``a`` for each ``b``:

.. code-block:: text

   g : Y → X
   hg : ∀ (b : Y), f (g b) = b

Here is the full proof in Lean.

.. code-block:: lean

   theorem exists_inverse_of_bijective {f : X → Y} (hf : Bijective f) :
       ∃ g : Y → X, Inverse f g := by
     dsimp [Bijective] at hf
     obtain ⟨h_inj, h_surj⟩ := hf
     dsimp [Surjective] at h_surj
     choose g hg using h_surj
     use g
     dsimp [Inverse]
     constructor
     · -- prove `g ∘ f = id`
       ext x
       dsimp [Injective] at h_inj
       apply h_inj
       calc f ((g ∘ f) x) = f (g (f x)) := by rfl
         _ = f x := by apply hg
         _ = f (id x) := by rfl
     · -- prove `f ∘ g = id`
       ext y
       apply hg

.. _inverse_to_bijection:

Example
~~~~~~~

.. admonition:: Proposition

   Let :math:`f : X \to Y` and :math:`g : Y \to X` be functions, with :math:`g : Y \to X` inverse
   to :math:`f : X \to Y`.  Then :math:`f : X \to Y` is bijective.

.. admonition:: Proof

   We first show :math:`f` is injective.  Indeed, let :math:`x_1` and :math:`x_2` be of type
   :math:`X`, and suppose that  :math:`f(x_1)=f(x_2)`.  Then

   .. math::

      x_1&=\operatorname{Id}_X(x_1)\\
      &=(g\circ f)(x_1)\\
      &=g(f(x_1))\\
      &=g(f(x_2))\\
      &=(g\circ f)(x_2)\\
      &=\operatorname{Id}_X(x_2)\\
      &=x_2.

   We now show that :math:`f` is surjective.  Indeed, let :math:`y` be of type :math:`Y`.  Then

   .. math::

      f(g(y))&=(f\circ g)(y)\\
      &=\operatorname{Id}_Y(y)\\
      &=y.

.. code-block:: lean

   theorem bijective_of_inverse {f : X → Y} {g : Y → X} (h : Inverse f g) :
       Bijective f := by
     dsimp [Inverse] at h
     obtain ⟨hgf, hfg⟩ := h
     constructor
     · -- `f` is injective
       intro x1 x2 hx
       calc x1 = id x1 := by rfl
         _ = (g ∘ f) x1 := by rw [hgf]
         _ = g (f x1) := by rfl
         _ = g (f x2) := by rw [hx]
         _ = (g ∘ f) x2 := by rfl
         _ = id x2 := by rw [hgf]
         _ = x2 := by rfl
     · -- `f` is surjective
       intro y
       use g y
       calc f (g y) = (f ∘ g) y := by rfl
         _ = id y := by rw [hfg]
         _ = y := by rfl

.. _bijective_iff_inverse:

Example
~~~~~~~

.. admonition:: Theorem

   Let :math:`f : X \to Y` be a function.  Then :math:`f` is bijective, if and only if there
   exists a function :math:`g : Y \to X` which is inverse to :math:`f`.

.. admonition:: Proof

   The first direction is given by :numref:`Example %s <bijective_to_inverse>`, and the second
   direction by :numref:`Example %s <inverse_to_bijection>`.

.. code-block:: lean

   theorem bijective_iff_exists_inverse (f : X → Y) :
       Bijective f ↔ ∃ g : Y → X, Inverse f g := by
     constructor
     · apply exists_inverse_of_bijective
     · intro h
       obtain ⟨g, H⟩ := h
       apply bijective_of_inverse H

Exercises
~~~~~~~~~

1. Consider the following functions :math:`a` and :math:`b` from the Humour type (see
   :numref:`Example %s <humour>`) to itself. Write down a function :math:`c` from the Humour type
   to itself, so that :math:`b \circ a=c`.

   When you have the right function written down, the included proof will work.

   .. code-block:: lean

      def a : Humour → Humour
        | melancholic => sanguine
        | choleric => choleric
        | phlegmatic => phlegmatic
        | sanguine => melancholic

      def b : Humour → Humour
        | melancholic => phlegmatic
        | choleric => phlegmatic
        | phlegmatic => melancholic
        | sanguine => sanguine

      def c : Humour → Humour
        | melancholic => sorry
        | choleric => sorry
        | phlegmatic => sorry
        | sanguine => sorry

      example : b ∘ a = c := by
        ext x
        cases x <;> exhaust

2. Consider the function :math:`u:\mathbb{R}\to\mathbb{R}` defined by, :math:`u(x)=5x+1`. Write
   down a function :math:`v:\mathbb{R}\to\mathbb{R}` which is inverse to :math:`u`, and prove it.

   .. code-block:: lean

      def u (x : ℝ) : ℝ := 5 * x + 1

      noncomputable def v (x : ℝ) : ℝ := sorry

      example : Inverse u v := by
        sorry

3. Let :math:`f : X \to Y` and :math:`g : Y \to Z` be injective functions.  Show that
   :math:`g \circ f` is also injective.

   .. code-block:: lean

      example {f : X → Y} (hf : Injective f) {g : Y → Z} (hg : Injective g) :
          Injective (g ∘ f) := by
        sorry

4. Let :math:`f : X \to Y` and :math:`g : Y \to Z` be surjective functions.  Show that
   :math:`g \circ f` is also surjective.

   .. code-block:: lean

      example {f : X → Y} (hf : Surjective f) {g : Y → Z} (hg : Surjective g) :
          Surjective (g ∘ f) := by
        sorry

5. Let :math:`f : X \to Y` be a surjective function.  Show that there exists a function
   :math:`g : Y \to Z`, such that :math:`f \circ g=\operatorname{Id}_Y`.

   .. code-block:: lean

      example {f : X → Y} (hf : Surjective f) : ∃ g : Y → X, f ∘ g = id := by
        sorry

6. Let :math:`f : X \to Y` and :math:`g : Y \to X` be functions, with :math:`g` inverse
   to :math:`f`.  Show that :math:`f` is inverse to :math:`g`.

   .. code-block:: lean

      example {f : X → Y} {g : Y → X} (h : Inverse f g) : Inverse g f := by
        sorry

7. Let :math:`f : X \to Y` and :math:`g_1, g_2 : Y \to X` be functions, with both :math:`g_1` and
   :math:`g_1` inverse to :math:`f`.  Show that :math:`g_1=g_2`.

   This problem says that if a function :math:`f` has an inverse, then that inverse is unique.

   .. code-block:: lean

      example {f : X → Y} {g1 g2 : Y → X} (h1 : Inverse f g1) (h2 : Inverse f g2) :
          g1 = g2 := by
        sorry

.. rubric:: Footnotes

.. [#] Experts will recognize this as the
   `axiom of choice <https://en.wikipedia.org/wiki/Axiom_of_choice>`_.
