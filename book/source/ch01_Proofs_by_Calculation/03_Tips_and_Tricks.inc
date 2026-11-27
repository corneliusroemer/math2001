.. _tips_and_tricks:

Tips and tricks
---------------

Example
~~~~~~~

In this section we will cover some tips and tricks for actually coming up with
a proof by calculation.

.. admonition:: Problem

   Let :math:`a` and :math:`b` be integers and suppose that :math:`a = 2b + 5`
   and :math:`b = 3`.  Show that :math:`a = 11`.

Since the goal in this problem is to show that :math:`a=11`, we already know that
the solution will look something like this:

.. math::

   a&=\ldots\\
   &=\ldots\\
   &=11.

Casting around for ideas, we see that one of the hypotheses, :math:`a = 2b + 5`,
has :math:`a` on the left-hand side.  So we put that as the first step of the
calculation, and the rest of the steps write themselves.

.. admonition:: Solution

   .. math::

      a &= 2b + 5 \\
      &= 2 \cdot 3 + 5 \\
      &= 11.

.. code-block:: lean

   example {a b : ℤ} (h1 : a = 2 * b + 5) (h2 : b = 3) : a = 11 :=
     sorry

.. _easy_eq:

Example
~~~~~~~

More commonly, none of the hypotheses have a left- or right-hand side which
exactly appears in the goal.  Here is an example.

.. admonition:: Problem

   Let :math:`x` be an integer and suppose that :math:`x+4=2`.  Show that
   :math:`x=-2`.

Since the goal in this problem is to show that :math:`x=-2`, we already know that
the solution will look something like this:

.. math::

   x&=\ldots\\
   &=\ldots\\
   &=-2.

Our only hypothesis has an :math:`x+4` on the left-hand side, so we create an
:math:`x+4` in our goal by adding and subtracting :math:`4` from :math:`x`,
like this: :math:`x=(x+4)-4`.  Then the rest of the proof works out easily.

.. admonition:: Solution

   .. math::

      x&=(x+4)-4\\
      &=2-4\\
      &=-2.

.. code-block:: lean

   example {x : ℤ} (h1 : x + 4 = 2) : x = -2 :=
     sorry

.. _1_3_3:

Example
~~~~~~~

Sometimes we need to perform this process, of "creating" one side of a
hypothesis inside the goal, more than once.

.. admonition:: Problem

   Let :math:`a` and :math:`b` be real numbers and suppose that :math:`a-5b=4`
   and :math:`b+2=3`.  Show that :math:`a=9`.

In the first step of the solution we "create" an :math:`a-5b`; later in the third
step we "create" a :math:`b+2`.

.. admonition:: Solution

   .. math::

      a
      &= (a - 5b) + 5b\\
      &= 4 + 5b \\
      &= -6 + 5(b + 2) \\
      &= -6 + 5 \cdot 3 \\
      &= 9.

.. code-block:: lean

   example {a b : ℝ} (h1 : a - 5 * b = 4) (h2 : b + 2 = 3) : a = 9 :=
     sorry

.. _eq_with_div:

Example
~~~~~~~

We might need to use both addition/subtraction and multiplication/division to
"create" one side of the hypothesis.

.. admonition:: Problem

   Let :math:`w` be a rational number and suppose that :math:`3w+1=4`.
   Show that :math:`w=1`.

.. admonition:: Solution

   .. math::

      w&=\frac{3w+1}{3}-\frac{1}{3}\\
      &=\frac{4}{3}-\frac{1}{3}\\
      &=1.

.. code-block:: lean

   example {w : ℚ} (h1 : 3 * w + 1 = 4) : w = 1 :=
     sorry

Example
~~~~~~~

This technique also works for the classic, Algebra I-style equations.
Consider the following problem:

.. admonition:: Problem

   Let :math:`x` be an integer and suppose that :math:`2x + 3 = x`.
   Show that :math:`x=-3`.

You might have been taught to solve this kind of equation by subtracting and
rearranging, something like this:

.. math::

   2x+3&=x\\
   2x+3-x&=x-x\\
   x + 3&= 0\\
   x &=-3.

But the solution can also be presented as a proof by calculation, by
"creating" a :math:`2x+3`.

.. admonition:: Solution

   .. math::

      x&=(2x+3)-x-3\\
      &=x-x-3\\
      &=-3.

.. code-block:: lean

   example {x : ℤ} (h1 : 2 * x + 3 = x) : x = -3 :=
     sorry

.. _simultaneous:

Example
~~~~~~~

Likewise, you have probably seen before systems of simultaneous equations like
the following:

.. admonition:: Problem

   Let :math:`x` and :math:`y` be integers and suppose that :math:`2x-y=4`
   and :math:`y-x+1=2`.  Prove that :math:`x=5`.

You  might have been taught to solve systems like these by adding or subtracting
equations to eliminate the variable not of interest, then solving the remaining
one-variable equation.

.. math::

   2x-y&=4
   &
   \hspace{1cm}&(1)

   y-x+1&=2
   &
   \hspace{1cm}&(2)

   (2x-y)+(y-x+1)&=4+2
   &
   \hspace{1cm}&\text{by adding (1) and (2)}

   x +1&=6
   &
   \hspace{1cm}&

   x&=5
   &
   \hspace{1cm}&

But this argument can also be presented as a proof by calculation, which has the
advantage that there is no magic "add (1) and (2)" line requiring an annotation
for the reader to follow.

.. admonition:: Solution

   .. math::

      x &=(2x-y)+(y-x+1)-1\\
      &=4+2-1\\
      &= 5.

.. code-block:: lean

   example {x y : ℤ} (h1 : 2 * x - y = 4) (h2 : y - x + 1 = 2) : x = 5 :=
     sorry

Example
~~~~~~~

Here is another example of a system of simultaneous equations solved by forming
a clever combination of the hypotheses.

.. admonition:: Problem

   Let :math:`u` and :math:`v` be rational numbers, and suppose that
   :math:`u+2v=4` and :math:`u-2v=6`. Show that :math:`u=5`.

.. admonition:: Solution

   .. math::

      u &= \frac{(u+2v)+(u-2v)}{2}\\
      &=\frac{4+6}{2}\\
      &=5.

.. code-block:: lean

   example {u v : ℚ} (h1 : u + 2 * v = 4) (h2 : u - 2 * v = 6) : u = 5 :=
     sorry

Example
~~~~~~~

And another -- in this case we have to combine the tricks of the last two examples, taking varying
multiples of the hypotheses to cancel the :math:`y` and then dividing through by the multiple of
:math:`x` that is left.

.. admonition:: Problem

   Let :math:`x` and :math:`y` be real numbers, and suppose that
   :math:`x + y = 4` and :math:`5x-3y=4`. Show that :math:`x=2`.

.. admonition:: Solution

   .. math::

      x &= \frac{3(x+y)+(5x-3y)}{8}\\
      &=\frac{3\cdot 4+4}{8}\\
      &=2.

.. code-block:: lean

   example {x y : ℝ} (h1 : x + y = 4) (h2 : 5 * x - 3 * y = 4) : x = 2 :=
     sorry

Example
~~~~~~~

Finally, let's do a few examples involving equations of degree greater than one.

.. admonition:: Problem

   Let :math:`a` and :math:`b` be rational numbers and suppose that
   :math:`a-3=2b`. Show that :math:`a ^ 2 - a + 3 = 4 b ^ 2 + 10  b + 9`.

.. admonition:: Solution

   .. math::

      a ^ 2 - a + 3 &=\left[(a-3)^2+6a-9\right]-a+3\\
      &=(a-3)^2+5a-6\\
      &=(a-3)^2+5[(a-3)+3]-6\\
      &=(a-3)^2+5(a-3)+9\\
      &=(2b)^2+5(2b)+9\\
      &=4b^2+10b+9.

The proof above has a few more steps than necessary, to explain how you might come up
with this proof:  first you deal with the :math:`a^2` term by introducing an
:math:`(a-3)^2` and adding/subtracting off the extra terms; then simplify; then
deal with the :math:`a` term; then simplify; then substitute and simplify again.
It could be shortened to a proof in which successive purely-algebra steps are
combined, leaving something as short as possible: one step consisting of a
big algebraic calculation, one substitution step, then one more algebra step.

.. admonition:: Solution

   .. math::

      a ^ 2 - a + 3 &=(a-3)^2+5(a-3)+9\\
      &=(2b)^2+5(2b)+9\\
      &=4b^2+10b+9.

.. code-block:: lean

   example {a b : ℚ} (h1 : a - 3 = 2 * b) : a ^ 2 - a + 3 = 4 * b ^ 2 + 10 * b + 9 :=
     sorry

Example
~~~~~~~

Here's another example with terms of degree greater than one.

.. admonition:: Problem

   Let :math:`z` be a real number and suppose that :math:`z^2-2=0`.
   Show that :math:`z ^ 4 - z ^ 3 - z ^ 2 + 2 z + 1=3`.

.. admonition:: Solution

   .. math::

      z ^ 4 - z ^ 3 - z ^ 2 + 2 z + 1
      &=(z ^ 2 - z + 1) (z ^ 2 - 2)+3\\
      &=(z^2-z+1)\cdot 0+3\\
      &=3.

That seems almost too slick, right?  In my scratch work, I came up with this solution
using the method of `polynomial long division <https://en.wikipedia.org/wiki/Polynomial_long_division>`_,
which you may have been taught before:
when :math:`z ^ 4 - z ^ 3 - z ^ 2 + 2 z + 1` is divided by :math:`z^2-2` it gives a quotient of
:math:`z ^ 2 - z + 1` and remainder of :math:`3`.
But in the proof, it doesn't matter what method was used to discover the fact that

.. math::

   z ^ 4 - z ^ 3 - z ^ 2 + 2 z + 1=(z ^ 2 - z + 1) (z ^ 2 - 2)+3.

This is a purely algebraic identity which can be easily checked by expanding
and simplifying, so you can state the result without writing out the method.

.. code-block:: lean

   example {z : ℝ} (h1 : z ^ 2 - 2 = 0) : z ^ 4 - z ^ 3 - z ^ 2 + 2 * z + 1 = 3 :=
     sorry

Exercises
~~~~~~~~~

Give proofs by calculation for each of the following problems.

1. Let :math:`x` and :math:`y` be real numbers and suppose that :math:`x = 3`
   and :math:`y = 4x - 3`.  Show that :math:`y = 9`.

   .. code-block:: lean

      example {x y : ℝ} (h1 : x = 3) (h2 : y = 4 * x - 3) : y = 9 :=
        sorry

2. Let :math:`a` and :math:`b` be integers and suppose that :math:`a-b=0`.
   Show that :math:`a=b`.

   .. code-block:: lean

      example {a b : ℤ} (h : a - b = 0) : a = b :=
        sorry

3. Let :math:`x` and :math:`y` be integers and suppose that :math:`x-3y=5`
   and :math:`y=3`. Show that :math:`x=14`.

   .. code-block:: lean

      example {x y : ℤ} (h1 : x - 3 * y = 5) (h2 : y = 3) : x = 14 :=
        sorry

4. Let :math:`p` and :math:`q` be rational numbers and suppose that :math:`p-2q=1`
   and :math:`q=-1`.  Show that :math:`p=-1`.

   .. code-block:: lean

      example {p q : ℚ} (h1 : p - 2 * q = 1) (h2 : q = -1) : p = -1 :=
        sorry

5. Let :math:`x` and :math:`y` be rational numbers and suppose that :math:`y+1=3`
   and :math:`x+2y=3`.  Show that :math:`x=-1`.

   .. code-block:: lean

      example {x y : ℚ} (h1 : y + 1 = 3) (h2 : x + 2 * y = 3) : x = -1 :=
        sorry

6. Let :math:`p` and :math:`q` be integers and suppose that :math:`p+4q=1` and
   :math:`q-1=2`.  Show that :math:`p=-11`.

   .. code-block:: lean

      example {p q : ℤ} (h1 : p + 4 * q = 1) (h2 : q - 1 = 2) : p = -11 :=
        sorry

7. Let :math:`a`, :math:`b` and :math:`c` be real numbers and suppose that
   :math:`a+2b+3c=7`, :math:`b+2c=3` and :math:`c=1`.  Show that :math:`a=2`.

   .. code-block:: lean

      example {a b c : ℝ} (h1 : a + 2 * b + 3 * c = 7) (h2 : b + 2 * c = 3)
          (h3 : c = 1) : a = 2 :=
        sorry

8. Let :math:`u` and :math:`v` be rational numbers and suppose that
   :math:`4u+v=3` and :math:`v=2`.  Show that :math:`u=1/4`.

   .. code-block:: lean

      example {u v : ℚ} (h1 : 4 * u + v = 3) (h2 : v = 2) : u = 1 / 4 :=
        sorry

9. Let :math:`c` be a rational number and suppose that :math:`4 c + 1 = 3 c - 2`.
   Show that :math:`c = -3`.

   .. code-block:: lean

      example {c : ℚ} (h1 : 4 * c + 1 = 3 * c - 2) : c = -3 :=
        sorry

10. Let :math:`p` be a real number and suppose that :math:`5 p - 3 = 3 p + 1`.
    Show that :math:`p = 2`.

    .. code-block:: lean

       example {p : ℝ} (h1 : 5 * p - 3 = 3 * p + 1) : p = 2 :=
         sorry

11. Let :math:`x` and :math:`y` be integers and suppose that :math:`2x+y=4` and
    :math:`x+y=1`. Show that :math:`x=3`.

    .. code-block:: lean

       example {x y : ℤ} (h1 : 2 * x + y = 4) (h2 : x + y = 1) : x = 3 :=
         sorry

12. Let :math:`a` and :math:`b` be real numbers and suppose that
    :math:`a + 2  b = 4` and :math:`a - b = 1`. Show that :math:`a = 2`.

    .. code-block:: lean

       example {a b : ℝ} (h1 : a + 2 * b = 4) (h2 : a - b = 1) : a = 2 :=
         sorry

13. Let :math:`u` and :math:`v` be real numbers and suppose that :math:`u+1=v`.
    Show that :math:`u^2+3u+1=v^2+v-1`.

    .. code-block:: lean

       example {u v : ℝ} (h1 : u + 1 = v) : u ^ 2 + 3 * u + 1 = v ^ 2 + v - 1 :=
         sorry

14. Let :math:`t` be a rational number and suppose that :math:`t^2-4=0`.
    Show that :math:`t^4 + 3t^3 - 3t^2 - 2 t - 2 = 10t+2`.

    .. code-block:: lean

       example {t : ℚ} (ht : t ^ 2 - 4 = 0) :
           t ^ 4 + 3 * t ^ 3 - 3 * t ^ 2 - 2 * t - 2 = 10 * t + 2 :=
         sorry

15. :math:`\!\!\!\!{^*}` Let :math:`x` and :math:`y` be real numbers and suppose
    that :math:`x + 3 = 5` and :math:`2x - yx = 0`.  Show that :math:`y = 2`.

    .. code-block:: lean

       example {x y : ℝ} (h1 : x + 3 = 5) (h2 : 2 * x - y * x = 0) : y = 2 :=
         sorry

16. :math:`\!\!\!\!{^*}` Let :math:`p`, :math:`q` and :math:`r` be rational numbers and
    suppose that :math:`p + q + r = 0` and :math:`pq + pr + qr = 2`. Show that
    :math:`p ^ 2 + q ^ 2 + r ^ 2 = -4`.

    .. code-block:: lean

       example {p q r : ℚ} (h1 : p + q + r = 0) (h2 : p * q + p * r + q * r = 2) :
           p ^ 2 + q ^ 2 + r ^ 2 = -4 :=
         sorry
